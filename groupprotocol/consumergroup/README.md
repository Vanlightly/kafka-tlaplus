# Consumer Group Protocol (KIP-848 + KIP-1082) Specification

A TLA+ specification of Apache Kafka's consumer group rebalance protocol implementing [KIP-848: The Next Generation of the Consumer Rebalance Protocol](https://cwiki.apache.org/confluence/display/KAFKA/KIP-848%3A+The+Next+Generation+of+the+Consumer+Rebalance+Protocol) and [KIP-1082: Enable ID Generation for Clients over the ConsumerGroupHeartbeat RPC](https://cwiki.apache.org/confluence/display/KAFKA/KIP-1082%3A+Enable+ID+Generation+for+Clients+over+the+ConsumerGroupHeartbeat+RPC), audited line-by-line against Apache Kafka `trunk` (`81ba12e292`) and compatible with both **TLC** and **warpspec** (CPU JIT and CUDA GPU).

## Implementation Issues Discovered in Apache Kafka `trunk`

Auditing and model-checking the faithful specification of Apache Kafka `trunk` (`81ba12e292`) uncovered **two concrete protocol bugs** in the shipped consumer client / coordinator interaction. Both are isolated behind explicit boolean constants (`FixOwnedPartitionsReport` and `FixStaleFencedTransition`) with dedicated issue-reproduction `.cfg` files that reproduce each failure in ~1 second:

### Issue #1 — Premature Partition Release & Double Assignment (`FixOwnedPartitionsReport = FALSE`)

- **Affected Apache Kafka code:**
  - [`ConsumerHeartbeatRequestManager.java`](https://github.com/apache/kafka/blob/trunk/clients/src/main/java/org/apache/kafka/clients/consumer/internals/ConsumerHeartbeatRequestManager.java) (`HeartbeatState.buildRequestData()`): sets `topicPartitions` from `membershipManager.currentAssignment().partitions` whenever `sendAllFields || !local.equals(sentFields.localAssignment)`.
  - [`AbstractMembershipManager.java`](https://github.com/apache/kafka/blob/trunk/clients/src/main/java/org/apache/kafka/clients/consumer/internals/AbstractMembershipManager.java) (`maybeAbortReconciliation()`): only aborts an in-progress reconciliation if `state != RECONCILING || rejoinedWhileReconciliationInProgress`; it does **not** abort when `currentTargetAssignment` changes.
  - [`CurrentAssignmentBuilder.java`](https://github.com/apache/kafka/blob/trunk/group-coordinator/src/main/java/org/apache/kafka/coordinator/group/modern/consumer/CurrentAssignmentBuilder.java) (`computeNextAssignment()` and `build()`): when `ownedTopicPartitions != null` omits a partition `p` that is being revoked from member `c1`, `ownsRevokedPartitions()` returns `false`, so the coordinator **immediately frees `p` (`currentPartitionEpoch[p] = -1`) and advances `c1` to `STABLE` at the new epoch**, allowing another member `c2` to acquire `p` immediately.
  - [`ConsumerGroup.java`](https://github.com/apache/kafka/blob/trunk/group-coordinator/src/main/java/org/apache/kafka/coordinator/group/modern/consumer/ConsumerGroup.java) (`validateOffsetCommit()`): returns `CommitPartitionValidator.NO_OP` when `req.memberEpoch == member.memberEpoch()`, so once `c1` processes the broker response and adopts the new epoch, `c1` can both **fetch and commit offsets** for `p` while `c2` owns `p`.
- **Two independent triggers reproduced by the spec:**
  1. **Trigger 1a — Retriable heartbeat failure (`cg_issue1a_retriable_hb_double_assign.cfg`):** `c1` receives target `{p1, p2}` at epoch 2. Before `c1` finishes reconciling, `c2` joins (epoch 3: `c1 -> {p1}, c2 -> {p2}`). `c1` hits a retriable heartbeat failure (`DropHeartbeatRequest`), which runs `SentFields.reset()`. `c1`'s retry heartbeat sends `topicPartitions = []` (`currentAssignment`), causing the broker to release `p2` and bump `c1` to epoch 3 while `c1` starts/completes reconciliation of `{p1, p2}` and `c2` acquires `{p2}`. Violates `ValidMemberEpoch` in **9 states** and `NoDoubleClientAssignment` in **13 states**.
  2. **Trigger 1b — Client metadata lag with ZERO network faults (`cg_issue1b_metadata_lag_double_assign.cfg`, `NoNetworkDropSpec`):** Topic 1 is created (`CreateTopic`). `c1` joins and receives `{p1}` at epoch 2 while its metadata cache does not yet know topic 1. `c1` reconciles the resolvable subset `{}` and transitions to `ACKNOWLEDGING`. `c2` joins (epoch 3: `c1 -> {}, c2 -> {p1}`). `c1` sends its ack heartbeat carrying `topicPartitions = []` (`ACKNOWLEDGING -> RECONCILING`). The broker immediately frees `p1` and bumps `c1` to epoch 3 (`{}`). While that response is in flight, `c1` refreshes metadata (`ClientRefreshMetadata`), starts reconciling its still-stale target `{p1}`, receives the epoch 3 response (updating `client_epoch = 3` and `client_target = {}` without aborting reconciliation), and completes reconciliation (`client_assigned = {p1}`) while `c2` acquires `{p1}`. Violates `ValidMemberEpoch` in **12 states** and `NoDoubleClientAssignment` in **17 states** with **zero network drops, zero crashes, and zero timeouts**.
- **Verified fix (`FixOwnedPartitionsReport = TRUE`):** The client reports `currentAssignment \union currentTargetAssignment \union activeReconcilingAssignment` in `topicPartitions` so it never reports a partition as unowned while it is still pending or actively undergoing reconciliation.

### Issue #2 — `STALE -> FENCED` `IllegalStateException` on In-Flight Fencing Response (`FixStaleFencedTransition = FALSE`)

- **Affected Apache Kafka code:**
  - [`AbstractMembershipManager.java`](https://github.com/apache/kafka/blob/trunk/clients/src/main/java/org/apache/kafka/clients/consumer/internals/AbstractMembershipManager.java) (`transitionToFenced()`): guards `PREPARE_LEAVING`, `LEAVING`, and `UNSUBSCRIBED`, but **omits `STALE`** (and `FATAL`).
  - [`AbstractHeartbeatRequestManager.java`](https://github.com/apache/kafka/blob/trunk/clients/src/main/java/org/apache/kafka/clients/consumer/internals/AbstractHeartbeatRequestManager.java) (`poll()` and `onUnexpectedResponseHandlingError()`): when `pollTimer.isExpired()` fires while a regular heartbeat is in flight, the client transitions `-> PREPARE_LEAVING -> LEAVING -> STALE` and calls `heartbeatRequestState.reset()`.
  - [`MemberState.java`](https://github.com/apache/kafka/blob/trunk/clients/src/main/java/org/apache/kafka/clients/consumer/internals/MemberState.java): neither `FENCED.previousValidStates` nor `FATAL.previousValidStates` contains `STALE`.
- **Failure reproduced (`cg_issue2_stale_fenced_crash.cfg`):** `c1` joins, expires on the coordinator (`LiveMemberExpired`), and sends a heartbeat whose `UNKNOWN_MEMBER_ID` (or `FENCED_MEMBER_EPOCH`) response is in flight when `PollTimerExpired` transitions `c1` to `STALE`. When the response arrives, `transitionToFenced()` invokes `transitionTo(MemberState.FENCED)` from `STALE`, throwing `IllegalStateException("Invalid state transition from STALE to FENCED")`. `onUnexpectedResponseHandlingError()` catches it, enqueues a fatal `KafkaException` to the application thread, and calls `transitionToFatal()` from `STALE` (throwing a **second** `IllegalStateException`). Violates `NoIllegalState` in **7 states**.
- **Companion note:** Because `AbstractHeartbeatRequestManager.poll()` also calls `heartbeatRequestState.reset()` on poll-timer expiry, if the in-flight pre-`STALE` heartbeat instead succeeded with `OK` and arrives after `maybeRejoinStaleMember()` transitions the client `STALE -> JOINING`, `onHeartbeatSuccess()` accepts the stale pre-leave epoch and assignment (because `JOINING` is not in `isNotInGroup()`).
- **Verified fix (`FixStaleFencedTransition = TRUE`):** `transitionToFenced()` ignores fencing responses while in `STALE` (or `FATAL`), matching `UNSUBSCRIBED`.

## Coordinator & Client State Machines

### Coordinator Member States (`group-coordinator/.../modern/MemberState.java`)

```text
Stable               -> UnrevokedPartitions   (new target revokes owned partitions, or unsubscribed/deleted topic removed)
                     -> UnreleasedPartitions  (new target assigns partition still held in part_epoch by another member)
                     -> Stable                (new target reconciled immediately with no revocations or unreleased partitions)
UnrevokedPartitions  -> UnrevokedPartitions   (client still reports any pending_rev partition, or topic removed)
                     -> UnreleasedPartitions  (all pending_rev released, but target includes unreleased partitions)
                     -> Stable                (all pending_rev released and all target partitions acquired)
UnreleasedPartitions -> UnrevokedPartitions   (target changed and now revokes owned partitions)
                     -> UnreleasedPartitions  (some target partitions remain held by another member)
                     -> Stable                (all target partitions acquired at target_epoch)
```

### Client Member States (`clients/.../consumer/internals/MemberState.java`)

```text
Unsubscribed   -> Joining        (Resubscribe + onConsumerPoll)
               -> PrepareLeaving (leaveGroup)
Joining        -> Stable         (heartbeat success with already-reconciled empty assignment)
               -> Reconciling    (heartbeat success with new target assignment)
               -> Fenced         (FencedMemberEpoch / UnknownMemberId)
               -> PrepareLeaving (StartLeaveGroup, or PollTimerExpired -> Leaving -> Stale)
Reconciling    -> Reconciling    (new target assignment received while reconciling)
               -> Acknowledging  (CompleteReconciliation or StartReconciliation fast path)
               -> Stable         (broker clears target back to currentAssignment)
               -> Fenced / PrepareLeaving
Acknowledging  -> Stable         (heartbeat sent and targetAssignmentReconciled)
               -> Reconciling    (heartbeat sent with unresolved/newer target remaining)
               -> Fenced / PrepareLeaving
Stable         -> Reconciling    (heartbeat success with new target assignment)
               -> Fenced / PrepareLeaving
Fenced         -> Joining        (CompleteFencedCallback after onPartitionsLost)
               -> Unsubscribed   (StartLeaveGroup while fenced)
PrepareLeaving -> Leaving        (CompleteLeaveCallbacks -> epoch = -1)
               -> Unsubscribed   (fenced while PrepareLeaving)
Leaving        -> Unsubscribed   (CallLeaveHeartbeat sent, or fenced/dropped)
               -> Stale          (PollTimerExpired fire-and-forget leave sent)
Stale          -> Joining        (CompleteStaleRelease + RejoinFromStale on next poll)
Fatal          -> (terminal)
```

## Safety, Action & Liveness Properties

### Safety Invariants
- **`TypeOK`:** Every variable remains within its finite typed domain (`MaxGroupEpoch`, `Incarnations`, `AllPartitions`, etc.).
- **`NoIllegalState`:** Neither client (`IllegalState`, `Fatal`) nor coordinator (`addPartitionEpochs` epoch-conflict assertion `coord_illegal`) hits an illegal state transition or assertion failure.
- **`NoDoubleClientAssignment`:** No two distinct active group members simultaneously own the same partition in `client_assigned`.
- **`NoDoubleCoordAssignment`:** No two distinct active coordinator members hold the same partition across `assigned \cup pending_rev`.
- **`ValidPartitionEpoch`:** Every partition's `part_epoch[p]` matches its unique active coordinator owner's `member_epoch` (or `-1` iff unowned).
- **`ValidCoordMemberState`:** Active coordinator members satisfy `1 <= member_epoch <= target_epoch`, `prev_epoch <= member_epoch`, `assigned \cap pending_rev = {}`, and `(state = "UnrevokedPartitions") <=> (pending_rev # {})`.
- **`ValidTargetAssignment`:** Target assignments never double-assign a partition, and whenever `group_epoch = target_epoch` and `~metadata_refresh_needed`, every existing partition of every subscribed topic is assigned to an active subscribed member.
- **`ValidGroupState`:** `group_status` matches `ComputeGroupStatus`, and when `"Stable"` every active member is `"Stable"` at `group_epoch` with `pending_rev = {}` and `assigned = target_assign`.
- **`ValidMemberEpoch`:** Once an active member has reached `target_epoch`, its client assignment `client_assigned` cannot contain any partition targeted to another active member.
- **`ValidClientState`:** Client `LocalAssignment` consistency (`Stable => TargetAssignmentReconciled /\ client_epoch > 0`, `Reconciling => ~TargetAssignmentReconciled`, `target_sync \in {"None", "Unreconciled"} => client_assigned = {}`, `target_sync = "None" => client_target = {}`).

### Action Properties
- **`GroupEpochIsMonotonic`:** `group_epoch` never decreases.
- **`CoordMemberEpochIsMonotonic`:** An active coordinator member's `member_epoch` never decreases.
- **`ClientMemberEpochIsMonotonic`:** A client's positive `client_epoch` never decreases within the same incarnation.

### Liveness Properties
- **`GroupStabilizes` (`<>[]Converged`):** Once finite perturbations settle, all active members converge to `Stable` at `group_epoch` with reconciled and acknowledged assignments, no pending callbacks or in-flight RPCs, no active offload task, and `group_status \in {"Empty", "Stable"}`.
- **`NoStuckClientState`:** No client stays permanently stuck in `Joining`, `Reconciling`, `Acknowledging`, `Fenced`, `PrepareLeaving`, `Leaving`, or `Stale`.
- **`NoStuckCoordMemberState`:** No active coordinator member stays permanently stuck in `UnrevokedPartitions` or `UnreleasedPartitions`.

## Model Architecture & Implementation Faithfulness

- **2-step non-atomic RPCs & bounded buffers:** No global message bag or history variable. Each `Call*` action atomically executes the client send logic **and** the coordinator's request handler in one step, placing the reply into a per-client 1-slot response buffer (`hb_res[c]` for regular heartbeats, `leave_res[c]` for leave heartbeats). As a result, **the only on-the-wire messages modeled are responses** (`hb_res[c] # Nil` and `leave_res[c] # "None"`); `client_sent_fields[c]` is purely client-local diff state (`SentFields`), not a wire message.

```text
  Client c                                                Coordinator
  ========                                                ===========

  Step 1 (atomic send + broker receive):
  +-----------------------------------+   direct invoke   +---------------------------------+
  | CallHeartbeat /                   | ----------------> | consumerGroupHeartbeat()        |
  | CallHeartbeatInlineAssign         |                   | (updates group/member/epochs)   |
  |  - updates client_sent_fields[c]  |                   +----------------+----------------+
  |  - onHeartbeatRequestGenerated()  |                                    |
  +-----------------------------------+                                    | writes reply
                                                                           v
                                                             +---------------------------+
                                                             | On-the-wire response slot |
  Step 2 (async delivery or drop):                           |   hb_res[c]  (or Nil)     |
  +-----------------------------------+   response arrives   +------------+--------------+
  | HandleHeartbeatResponse           | <---------------------------------+
  |  - clears hb_res[c] := Nil        |                      (or DropHeartbeatResponse:
  |  - applies epoch/assignment/error |                       clears slot & resets
  +-----------------------------------+                       client_sent_fields[c])

  Request-loss fault (never reaches coordinator):
  +-----------------------------------+
  | DropHeartbeatRequest              | --X  (coordinator untouched; client runs
  +-----------------------------------+       onHeartbeatRequestGenerated() + SentFields.reset())

  Leave RPC (parallel slot, FIFO response delivery):
  CallLeaveHeartbeat(c) ------> consumerGroupLeave() ------> leave_res[c] ------> HandleLeaveResponse(c)
  (allowed even while hb_res[c] # Nil, matching shouldSendLeaveHeartbeatNow();
   HandleLeaveResponse waits for hb_res[c] = Nil to preserve TCP FIFO order.)
```

  Request and response drops are explicit fault stones (`DropHeartbeatRequest`, `DropHeartbeatResponse`), exercising KIP-848's `previousMemberEpoch` lost-response recovery.
- **KIP-1082 fixed-domain member IDs:** Each consumer's member ID is modeled as `(c, client_meta[c].inc)` with `inc \in 0..MaxCrashes`. Leaving, fencing, and rejoining preserve `inc` (matching `AbstractMembershipManager.memberId = Uuid.randomUuid()`), while `ClientCrash` allocates `inc + 1` and leaves the old incarnation active on the coordinator until `DeadMemberExpired`. This eliminates unbounded member-ID counters and allows `SYMMETRY SymmClients` on symmetric safety configs.
- **Structured client state for readable traces:** Four headline client variables (`client_state`, `client_epoch`, `client_assigned`, `client_target`) stay top-level so trace diffs show membership and assignment changes cleanly, while secondary state is grouped into three flat records mirroring Apache Kafka's classes: `client_meta[c]` (`inc`, `subscribed`, `known_topics`, `target_sync`, `pending_cb`, `leave_in_prog`), `client_recon[c]` (`active`, `partitions`, `stale`, `rejoined`), and `client_sent_fields[c]` (`is_reset`, `subscribed`, `owned`, `ack_synced`).
- **Flat scalar domains for TLC & `warpspec`:** `Topics == 1..NumTopics`, `AllPartitions == 1..(NumTopics * MaxPartitionsPerTopic)` with `TopicOf(p)` / `PartIdxOf(p)`, and uniform sentinel records allow direct lowering to both `warpspec`'s Cranelift CPU JIT and CUDA PTX kernels.
- **Exact `LocalAssignment.localEpoch` bisimulation:** `AbstractMembershipManager`'s monotonically growing `LocalAssignment.localEpoch` is represented losslessly via `client_meta[c].target_sync \in {"None", "Unreconciled", "Outdated", "Synced"}` alongside `client_recon[c].stale` and `client_sent_fields[c].ack_synced`, capturing `maybeReconcile()`'s fast-path epoch bump (lines 898–908) without unbounded integer state growth.
- **Liveness discipline ("Control the Stones, Not the Ripples"):**
  - **Stones (unfair, budgeted by `MaxPerturbations`):** `ChangeSubscription`, `StartLeaveGroup`, `Resubscribe`, `PollTimerExpired`, `ClientCrash`, `LiveMemberExpired`, `DropHeartbeatRequest`, `DropHeartbeatResponse`, `CreateTopic`, `AddPartition`, `DeleteTopic`.
  - **Ripples (fair, unbudgeted):** `CallHeartbeat`, `CallHeartbeatInlineAssign`, `CallLeaveHeartbeat`, `HandleHeartbeatResponse`, `HandleLeaveResponse`, `StartReconciliation`, `CompleteReconciliation`, `CompleteLeaveCallbacks`, `CompleteFencedCallback`, `CompleteStaleRelease`, `RejoinFromStale`, `ClientRefreshMetadata`, `DeadMemberExpired`, `CompleteOffloadedAssignment`.
  - `Quiescent` permits stuttering strictly when `Converged` holds, so deadlock checking stays **enabled** on every safety and liveness config and catches any genuine non-converged deadlock immediately.
  - All non-protocol modeling guards are explicitly annotated inline with `NOT PART OF THE PROTOCOL`.
- **Server-side assignor modes (`AssignorMode`):**
  - `"Any"`: nondeterministically explores **all** valid partition assignments (arbitrary/adversarial assignors; symmetric).
  - `"Balanced"`: explores all count-balanced valid assignments (symmetric).
  - `"Uniform"`: deterministic round-robin balanced assignor mirroring Kafka's default `UniformAssignor` (`O(P * |Slots|)` with zero exponential branching, scaling cleanly to 3–4+ clients and 6+ partitions; do **not** combine with `SYMMETRY SymmClients`).
- **Key audit updates over earlier drafts:**
  - Exact coordinator member states (`Stable`, `UnrevokedPartitions`, `UnreleasedPartitions`) and `CurrentAssignmentBuilder` rules (`ownsRevokedPartitions` disjointness check, immediate stripping of deleted/unsubscribed topics on `hasSubscriptionChanged`, same-member `pending_rev` exception in `unreleased`, `previousMemberEpoch` update semantics).
  - Faithful `throwIfConsumerGroupMemberEpochIsInvalid` (allows epoch 0 recovery and `previousMemberEpoch` with `owned \subseteq assigned`; throws `FencedMemberEpochException` **without** removing the member).
  - Full client state machine including async `Fenced` / `PrepareLeaving` / `Stale` callbacks, `SentFields` diffing and reset, partial-resolution reconciliation under metadata lag, and toggleable `OffloadAssignor` (Kafka's default `group.consumer.assignor.offload.enable = true`).
- **Not modeled:** Static membership (`groupInstanceId`), regex subscriptions (`SubscribedTopicRegex`), classic-group upgrade/downgrade, user rebalance-callback exceptions, `OffsetCommit` / KIP-1251 per-partition assignment epochs, and client-side assignors.
- Uses only standard TLA+ modules (`Integers`, `FiniteSets`, `TLC`).

## Reading the Specification

Everything lives in the single self-contained file [`consumer_group_protocol.tla`](consumer_group_protocol.tla), ordered top-to-bottom as: constants/types/variables, `HELPERS`, `ACTIONS: STONES`, `ACTIONS: RIPPLES`, `TYPE CORRECTNESS` / `INVARIANTS` / `LIVENESS`, and `INIT, NEXT and SPEC` at the bottom. Starting at `Next`, `Stones`, and `Ripples` at the bottom is the fastest way to navigate to any action.

## Configurations

### Apache Kafka `trunk` Issue-Reproduction Configs (Expected to Fail)

| Config | Issue Reproduced | Fix Constants & Spec |
|---|---|---|
| `cg_issue1a_retriable_hb_double_assign.cfg` | **Issue #1a:** retriable HB error -> premature release & double assignment | `FixOwnedPartitionsReport = FALSE`, `Spec` |
| `cg_issue1b_metadata_lag_double_assign.cfg` | **Issue #1b:** `CreateTopic` + metadata lag -> double assignment (**zero network drops**) | `FixOwnedPartitionsReport = FALSE`, `NoNetworkDropSpec` |
| `cg_issue2_stale_fenced_crash.cfg` | **Issue #2:** in-flight `UnknownMemberId` arrives in `STALE` -> `IllegalStateException` | `FixStaleFencedTransition = FALSE`, `Spec` |

### Exhaustive Verification & Simulation Configs (With Fixes Enabled)

| Config | Focus | Key Parameters |
|---|---|---|
| `cg_basic_liveness.cfg` | Core KIP-848 + KIP-1082 safety & liveness (inline assignor) | 2 clients, 2 topics, `p=1`, `MaxCrashes=1`, `Offload=FALSE`, `Any`, `LivenessSpec` |
| `cg_offload_liveness.cfg` | Offloaded async target assignment + metadata + crashes | 2 clients, 2 topics, `p=1`, `MaxCrashes=1`, `Meta=TRUE`, `Offload=TRUE`, `Any`, `LivenessSpec` |
| `cg_metadata_liveness.cfg` | `CreateTopic` + metadata lag + `AddPartition` + `DeleteTopic` | 2 clients, 2 topics (`Init=0, Max=2`), `p=2`, `Meta=TRUE`, `Offload=TRUE`, `Any`, `LivenessSpec` |
| `cg_3clients_liveness.cfg` | 3-client exhaustive safety & liveness (no symmetry) | 3 clients, 2 topics, `p=1`, `Uniform`, `LivenessSpec` |
| `cg_stress_p2_safety.cfg` | 2-perturbation stress safety (crashes + metadata + double faults) | 2 clients, 2 topics, `p=2`, `MaxCrashes=1`, `Meta=TRUE`, `Any`, `SYMMETRY SymmClients` |
| `cg_3clients_safety.cfg` | 3-client multi-partition safety (crashes + metadata) | 3 clients, 2 topics (`Max=2`, 4 partitions), `p=1`, `MaxCrashes=1`, `Meta=TRUE`, `Uniform` |
| `cg_large_sim.cfg` | Large-scale random trace simulation | 4 clients, 3 topics (`Max=2`, 6 partitions), `p=3`, `MaxCrashes=2`, `Meta=TRUE`, `Offload=TRUE`, `Uniform` |

## Running TLC & warpspec

### Running warpspec

Exhaustive safety + liveness on CPU JIT (deadlock checking remains enabled via `Quiescent`):

```bash
warpspec check groupprotocol/consumergroup/consumer_group_protocol.tla \
  groupprotocol/consumergroup/cg_offload_liveness.cfg \
  --cpu --cpu-backend jit
```

Exhaustive safety on CUDA GPU (or pass `--cpu --cpu-backend jit` for CPU):

```bash
warpspec check groupprotocol/consumergroup/consumer_group_protocol.tla \
  groupprotocol/consumergroup/cg_stress_p2_safety.cfg
```

Large-scale simulation:

```bash
warpspec check groupprotocol/consumergroup/consumer_group_protocol.tla \
  groupprotocol/consumergroup/cg_large_sim.cfg \
  --cpu --cpu-backend jit --simulate --num-traces 500000 --depth 100
```

### Running TLC

```bash
java -XX:+UseParallelGC -Xmx8g -cp path/to/tla2tools.jar tlc2.TLC \
  -cleanup -lncheck final -workers auto \
  -config groupprotocol/consumergroup/cg_basic_liveness.cfg \
  groupprotocol/consumergroup/consumer_group_protocol.tla
```

## Verification Results

### Issue-Reproduction Runs (Apache Kafka `trunk`, `81ba12e292`)

| Config | Invariant Violated | Trace Length | Checker & Time |
|---|---|---:|---|
| `cg_issue1a_retriable_hb_double_assign.cfg` | `ValidMemberEpoch` (`NoDoubleClientAssignment` at 13 states) | 9 states | `warpspec` JIT: 0.35s search (1.32s total) |
| `cg_issue1b_metadata_lag_double_assign.cfg` | `ValidMemberEpoch` (`NoDoubleClientAssignment` at 17 states, zero drops) | 12 states | `warpspec` JIT: 0.35s search (1.34s total) |
| `cg_issue2_stale_fenced_crash.cfg` | `NoIllegalState` (`STALE -> FENCED`) | 7 states | `warpspec` JIT: 0.13s search (0.63s total) |

### Exhaustive Safety + Liveness (BFS, Fixes Enabled — 0 Errors)

All runs below checked all 10 safety invariants, deadlock freedom, all 3 epoch-monotonicity action properties, and all 3 liveness properties (`GroupStabilizes`, `NoStuckClientState`, `NoStuckCoordMemberState`) with **0 errors**:

| Config | Key Parameters | Generated | Distinct | Depth | Checker & Time |
|---|---|---:|---:|---:|---|
| `cg_basic_liveness.cfg` | 2 clients, `p=1`, `MaxCrashes=1`, `Offload=FALSE`, `Any` | 4,419,369 | 813,162 | 41 | `warpspec` JIT: 1.26s search (15.8s total) |
| `cg_offload_liveness.cfg` | 2 clients, `p=1`, `MaxCrashes=1`, `Meta=TRUE`, `Offload=TRUE`, `Any` | 96,488,943 | 15,082,417 | 41 | `warpspec` JIT: 20.1s search (37.9s total) |
| `cg_metadata_liveness.cfg` | 2 clients, `Init=0, Max=2`, `p=2`, `Meta=TRUE`, `Offload=TRUE`, `Any` | 160,565,606 | 27,067,970 | 46 | `warpspec` JIT: 37.5s search (41.7s total) |
| `cg_3clients_liveness.cfg` | 3 clients, `p=1`, `Offload=FALSE`, `Uniform` | 146,654,246 | 22,675,183 | 56 | `warpspec` JIT: 34.1s search (37.3s total) |

### Exhaustive Safety (BFS) & Simulation (Fixes Enabled — 0 Errors)

All runs below checked all 10 safety invariants plus deadlock freedom with **0 errors**:

| Config | Key Parameters | Generated | Distinct | Depth | Checker & Time |
|---|---|---:|---:|---:|---|
| `cg_stress_p2_safety.cfg` | 2 clients, `p=2`, `MaxCrashes=1`, `Meta=TRUE`, `Any`, 2x symm | 243,396,759 | 34,401,263 | 56 | `warpspec` CUDA GPU: 8.27s search (43.9s total) |
| `cg_3clients_safety.cfg` | 3 clients, 4 parts (`Max=2`), `p=1`, `MaxCrashes=1`, `Meta=TRUE`, `Uniform` | 208,700,301 | 34,721,486 | 51 | `warpspec` CUDA GPU: 0.76s search (8.52s total) |
| `cg_large_sim.cfg` (sim) | 4 clients, 6 parts (`Max=2`), `p=3`, `MaxCrashes=2`, `Meta=TRUE`, `Offload=TRUE`, `Uniform` | 535,086,402 | — | 100 | `warpspec` JIT `--simulate` (500K traces): 6.96s |

### Mutation Tests (Confirming Safety & Liveness Catch Injected Bugs)

| Injected Bug | Violation Caught | Counterexample |
|---|---|---|
| `FixOwnedPartitionsReport = FALSE` (Apache Kafka `trunk`, Issue #1a) | `ValidMemberEpoch` / `NoDoubleClientAssignment` | **9 states** / **13 states** (retriable HB drop) |
| `FixOwnedPartitionsReport = FALSE` under `NoNetworkDropSpec` (Issue #1b) | `ValidMemberEpoch` / `NoDoubleClientAssignment` | **12 states** / **17 states** (`CreateTopic` + metadata lag) |
| `FixStaleFencedTransition = FALSE` (Apache Kafka `trunk`, Issue #2) | `NoIllegalState` | **7 states** (`STALE -> FENCED` illegal transition) |
| Bypass `part_epoch` release check in `ComputeNextAssignment` | `NoDoubleCoordAssignment` | **3 states** (double coordinator assignment on join) |
| Skip `UnrevokedPartitions` state in `ComputeNextAssignment` | `ValidMemberEpoch` | **8 states** (epoch advances before client revokes) |
| Omit `metadata_refresh_needed` in `ApplyMetadataChange` | `ValidTargetAssignment` | **4 states** (`DeleteTopic` leaves deleted partition assigned) |
| Remove `~rec.rejoined` check in `CompleteReconciliation` | `ValidMemberEpoch` | **11 states** (stale pre-`STALE` reconciliation applied after rejoin) |
| Omit `LocalAssignment.localEpoch` bump on `StartReconciliation` fast path | `GroupStabilizes` (liveness) | **21-state lasso** (coordinator waits forever for ack) |
| Disable `ClientRefreshMetadata` under `CreateTopic` | `GroupStabilizes` (liveness) | **18-state lasso** (client stuck partially reconciling unknown topic) |
| Omit `SentFields.reset()` on `DropHeartbeatResponse` | `GroupStabilizes` (liveness) | **18-state lasso** (lost ack never resent) |
