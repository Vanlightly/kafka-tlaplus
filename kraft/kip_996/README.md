# KIP-996 (KRaft Pre-Vote) + KIP-853 (Reconfiguration) Specification

A self-contained TLA+ specification of Kafka KRaft implementing [KIP-996: Pre-Vote](https://cwiki.apache.org/confluence/display/KAFKA/KIP-996%3A+Pre-Vote) and toggleable [KIP-853: KRaft Controller Membership Changes](https://cwiki.apache.org/confluence/display/KAFKA/KIP-853%3A+KRaft+Controller+Membership+Changes), audited against Apache Kafka's Java Raft implementation (`org.apache.kafka.raft`) and compatible with both **TLC** and **warpspec**. See [`kraft/kip_853`](../kip_853/README.md) for the matching pre-KIP-996 twin without Pre-Vote.

## Election Disruption, Pre-Vote, and Partial-Visibility Liveness

KIP-996 introduces the `Prospective` state and a non-binding `PreVote` phase (`Follower -> Prospective -> Candidate`) before a voter is permitted to increment its durable `epoch` and campaign as a `Candidate`. This specification verifies both **non-disruption** (safety) and **partial-visibility liveness** across general stress configs and dedicated issue-specific configs.

### How KIP-996 Pre-Vote Is Modeled
- **No epoch bump on timeout:** When a voter's fetch or election timer expires (`FollowerFetchTimeout` / `ElectionTimeout`), it transitions to `Prospective` at its **existing `epoch`** rather than jumping to `Candidate` at `epoch + 1`.
- **Pre-Vote checks (`CallVote` with `pre_vote = TRUE`):** A peer grants a pre-vote only if:
  1. The caller's log is at least as up-to-date (`log_ok`), **and**
  2. The peer is not an active `Leader` and not a `Follower` holding an active leader lease (`has_fetched = TRUE`), i.e., `state \in {"Unattached", "Prospective", "Candidate", "Resigned"}` or `(state = "Follower" /\ ~has_fetched)`.
- **Transition out of `Prospective`:** Only after collecting a quorum of pre-votes does the voter increment `epoch` and become `Candidate` (`HandleVoteResponse` / `ConcludePreVote`). If a quorum becomes unreachable (`~IsQuorum(PotentialVotes)`), it exits `Prospective` back to `Follower` or `Unattached` without bumping `epoch`.

### Disruption and Liveness Scenarios Verified

1. **Issue 1 — Livelock under a permanent partial partition (`L -- F2 -- F1`):**
   - *Failure without Pre-Vote:* If only `L -x- F1` breaks while `F2` remains connected to both `L` and `F1`, `F1` times out, increments `epoch` (`e + 1`), and sends `Vote(e + 1)` to `F2`. Even if `F2` refuses the vote, seeing `e + 1` forces `F2` to bump its epoch and step down to `Unattached`; the next exchange with `L` forces `L` to step down. `{L, F2}` elect `L` again, and `F1` repeats the cycle — an **infinite election livelock** despite `{L, F2}` forming a healthy 2/3 majority.
   - *How the spec verifies it:* `DropServerLinks(L, {F1})` creates `L -- F2 -- F1` in **1 perturbation stone**, and `HealLink` has **no fairness** so the partition persists indefinitely.
     - Under general liveness configs (`LivenessSpec`), `LeaderStabilizes` (`<>[]FunctionalLeaderExists`) directly forbids infinite election thrashing.
     - Under `kip996_issue1_4_nondisruption.cfg` (`FollowerPartitionSpec`), `NoDisruptiveElection` proves **zero** epoch increments and **zero** leader step-downs (`state[InitLeader] = "Leader" /\ \A s \in AliveServers : epoch[s] = 1`), while `ValuesEventuallyPosAcked` proves every client write succeeds without `NegAck`.

2. **Issue 2 — Pre-Vote leader-lease deadlock without `CheckQuorum` (`L -- F1 -- {F2, F3}`):**
   - *Failure without `CheckQuorum`:* On a 4-node cluster (quorum 3/4), suppose `L` loses connectivity to `F2` and `F3` while staying connected to `F1` (`L -- F1 -- {F2, F3}`). `L` only reaches `{L, F1}` (2/4) and **cannot commit writes**. Meanwhile `{F2, F3}` only have 2/4 and **need `F1`'s pre-vote** to elect a new leader — but as long as `F1` keeps fetching from `L` (`has_fetched[F1] = TRUE`), `F1` denies every `PreVote` from `F2` and `F3`, **permanently deadlocking the cluster** even though `{F1, F2, F3}` is a connected 3/4 majority.
   - *How the spec verifies it:* `kip996_issue2_lease_deadlock.cfg` runs **full 4-node exhaustive safety + liveness** (`NetworkFaultLivenessSpec`, no symmetry), reaching `L -- F1 -- {F2, F3}` in **1 perturbation stone** via `DropServerLinks(L, {F2, F3})`. Fair `CheckQuorumResign(L)` forces `L` to resign so `F1`'s lease stops renewing and `{F1, F2, F3}` elect a committed leader (`LeaderStabilizes`). *(Unlike push-heartbeat Raft, where a one-way drop `F1 -x-> L` causes the same deadlock on 3 nodes, KRaft's pull-based `Fetch` requires bidirectional connectivity to refresh `has_fetched`.)*

3. **Issue 3 — `Prospective` liveness and leader discovery under partial/asymmetric visibility:**
   - *Failure mode:* Under asymmetric links (`SymmetricLinks = FALSE`) or partial partitions where a voter loses direct visibility to the active leader (including outbound blackholes `s -x-> peers`, inbound isolations `* -x-> target`, and one-way multi-server cuts), a server entering `Prospective` (or `Candidate` / `Resigned`) must neither stall indefinitely nor fail to discover a higher epoch/leader from reachable peers.
   - *How the spec verifies it:* `kip996_issue3_asymmetric_prospective.cfg` runs full 3-node asymmetric `LivenessSpec` with `DropServerLinks` (outbound multi-link drops) and `PartitionCluster` (inbound isolations `* -x-> target`). `NoStuckTransientState` verifies every server eventually exits `Prospective`, `Candidate`, and `Resigned` (`PotentialVotes` / `ConcludePreVote`, `HandleVoteResponse`, and epoch discovery via `CallVote` / `Unattached` `CallFetch`).

4. **Issue 4 — Disruptive isolated follower on heal (`{F1} | {L, F2, ...}`) and leader failover:**
   - *Disruption on heal:* Without Pre-Vote, an isolated follower repeatedly times out and bumps its local `epoch` while cut off, then forces the healthy leader to step down once when the partition heals. Because a one-time disruption still recovers afterward, general liveness properties alone do not catch it.
   - *How the spec verifies it:* `kip996_issue1_4_nondisruption.cfg` (`FollowerPartitionSpec`) exhaustively explores full follower isolation and arbitrary `HealLink` interleavings under `NoDisruptiveElection` + `ValuesEventuallyPosAcked` — directly catching any epoch bump or leader step-down on heal. Separately, `DropServerLinks(L, can_reach[L])` and `PartitionCluster(S)` verify leader isolation, failover, and survivable rack splits (e.g., 2-vs-3 on 5 nodes).

## Roles, State Transitions & Reconfiguration

A server is a **Voter** if it is contained in the voter set (`MembersOf(s)`) of the last `VotersCommand` in its log, and an **Observer** otherwise (either freshly started via `StartNewServer` or removed by a `VotersCommand`). Voters participate in elections and quorum commits; observers only fetch and never start elections, though an observer may still respond to `Vote`/`PreVote` requests when another server's older or uncommitted configuration still includes it.

State transitions (mirroring Kafka's [`QuorumState.java`](https://github.com/apache/kafka/blob/trunk/raft/src/main/java/org/apache/kafka/raft/QuorumState.java); note that KRaft's `Voted` state is represented as `Unattached` with `voted_for # Nil`):

```text
Unattached -> Unattached  (higher epoch, or granting a standard vote sets voted_for)
           -> Prospective (election timeout, no epoch bump)
           -> Follower    (discover leader at >= epoch)
Follower   -> Unattached  (higher epoch, or ObserverFetchTimeout for observers)
           -> Prospective (FollowerFetchTimeout for voters, no epoch bump)
           -> Follower    (discover leader at > epoch)
Prospective -> Candidate  (pre-vote quorum won -> increments epoch)
            -> Follower   (pre-vote lost with known leader, or leader discovered)
            -> Unattached (pre-vote lost without leader, or higher epoch)
Candidate  -> Leader      (standard vote quorum won -> appends LeaderChange)
           -> Prospective (election timeout on lost quorum)
           -> Follower    (leader discovered at >= epoch)
           -> Unattached  (higher epoch)
Leader     -> Resigned    (CheckQuorumResign, SpuriousLeaderResign, self-removal commit, or restart)
           -> Unattached  (higher epoch)
           -> Follower    (leader discovered at > epoch)
Resigned   -> Unattached  (ResignedTimeout -> increments epoch, or higher epoch)
           -> Follower    (leader discovered at > epoch)
```

Dynamic reconfiguration follows Raft's one-at-a-time membership change ([Raft PhD thesis](https://web.stanford.edu/~ouster/cgi-bin/papers/OngaroPhD.pdf)) rather than Joint Consensus, requiring a commit in the current epoch (`LeaderHasCommittedInCurrentEpoch`) before appending `AddVoter`/`RemoveVoter` to prevent the [single-server reconfiguration safety bug](https://groups.google.com/g/raft-dev/c/t4xj6dJTP6E). Servers activate a new configuration immediately upon appending or fetching `VotersCommand` (and revert if truncated). See [`kraft/kip_853/README.md`](../kip_853/README.md#roles-state-transitions--kip-853-reconfiguration) for details on observer-leader self-removal (`CommitsSelfRemoval`) and uncommitted-config nuances.

## Safety & Liveness Properties

### Safety Invariants
- **`TypeOK`:** Every variable stays within its finite typed domain and log/HWM bounds (`hwm[s] <= Len(log[s]) <= MaxLogLen`).
- **`NoIllegalState`:** No server hits a KRaft leadership-consistency (`HasConsistentLeader`) or HWM-monotonicity assertion failure.
- **`ElectionSafety`:** At most one leader is recognized by alive servers in any epoch.
- **`LogMatching`:** Full Raft Log Matching (including uncommitted entries) — if two alive servers' logs have the same epoch at index `i`, their prefixes `1..i` are identical.
- **`StateMachineSafety`:** All alive servers agree on every committed log entry up to their common `hwm`.
- **`LeaderCompleteness`:** Every `PosAcked` value is present in every non-stale leader's log.
- **`Durability`:** Every `PosAcked` value exists on at least one live voter.
- **`ValidRolesAndStates`:** Cached `voters[s]` matches `MembersOfLog(log[s])` and per-server role/quorum fields remain internally consistent.
- **`NoDisruptiveElection`** *(for `FollowerPartitionSpec`)*: `state[InitLeader] = "Leader" /\ \A s \in AliveServers : epoch[s] = 1`.

### Liveness Properties
- **`LeaderStabilizes` (`<>[]FunctionalLeaderExists`):** Strictly stronger than `~P ~> P`. Once finite perturbations settle, a functional leader (`IsFunctionalLeader`) — an active `Leader` that has **committed in its current epoch** (`LeaderHasCommittedInCurrentEpoch`) with a connected quorum of same-epoch followers holding active fetch leases (`has_fetched = TRUE`) — stays elected permanently. Directly catches both infinite election livelock (Issue #1) and lease deadlock (Issue #2).
- **`ValuesEventuallyAcked` (`Pending ~> PosAcked \/ NegAcked`):** Every pending client write is eventually positively or negatively acknowledged. (`ValuesEventuallyPosAcked` strengthens this to `Pending ~> PosAcked` under `FollowerPartitionSpec`.)
- **`NoStuckTransientState`:** Every server eventually exits `Prospective`, `Candidate`, and `Resigned` (`(state[s] = st) ~> (state[s] # st)`), catching stalled minority/partitioned voters even when the rest of the cluster already has a functional leader.
- **`ReconfigurationNotStuck` (`<>[]ConfigSettled(cid)`):** Every reconfiguration command stabilizes as either committed across all connected members of the functional leader (`IsFunctionalLeader`) or truncated from all of them.

## Model Architecture

- **2-step non-atomic RPCs & bounded buffers:** No global message bag or history variable. Each server holds at most one pending `FetchResponse` (`fetch_res[s]`), one pending `VoteResponse` per peer (`vote_res[s][peer]`), and one pending `BeginQuorumEpoch` epoch per `(leader, peer)` pair (`bqe_buf[ldr][peer]`). Handlers unconditionally clear their slots, and state transitions/restarts clear in-flight responses (`ResetConnections`, matching `resetConnections()` / `RequestManager.resetAll()`).
- **Structured link-level fault model (zero healing fairness):** Directed reachability `can_reach[s]` (`CanReach(a, b)` one-way, `Connected(a, b)` bidirectional) with two single-stone network drop actions instead of enumerating all $2^{E}$ link subsets:
  - `DropServerLinks(s, T)` — drops any nonempty subset `T \subseteq can_reach[s]` of server `s`'s active links (symmetric or directed), subsuming single-link drops (`|T| = 1`), partial quorum loss (`L -- F1 -- {F2, F3}`), and full server isolation (`T = can_reach[s]`).
  - `PartitionCluster(S)` — cuts all links between `S` and `AliveServers \ S` (`|S| >= 2`), covering survivable multi-server splits (2-vs-3 on 5 nodes, or 2-vs-2 with an observer) under `SymmetricLinks = TRUE`, and one-way multi-server cuts plus full inbound isolation (`* -x-> target`) under `SymmetricLinks = FALSE`.
  - **Viability invariant (non-protocol fault-model constraint):** Every link drop (`ApplyLinkDrop`) and permanent crash (`CrashPreservesViability`) requires `ClusterCanElect` to remain true — and, when reconfiguration is enabled, requires every active configuration to retain a connected majority (`ConfigHasConnectedQuorum`). Because an electable majority always exists, `HealLink` has **no fairness at all** — liveness is verified unconditionally even if partitions never heal.
- **Liveness discipline ("Control the Stones, Not the Ripples"):**
  - **Stones (unfair, budgeted):** `DropServerLinks`, `PartitionCluster`, `CrashLoseState`, `RestartWithState`, `SpuriousTimeout`, `SpuriousLeaderResign`, `DisruptiveBecomeCandidate` (budgeted by `MaxPerturbations`), optional `HealLink`, and bounded workload (`ClientWrite`, `StartNewServer`, `AddVoter`, `RemoveVoter`).
  - **Ripples (fair, unbudgeted):** `CheckQuorumResign`, `FollowerFetchTimeout`, `ObserverFetchTimeout`, `ElectionTimeout`, `ResignedTimeout`, `ConcludePreVote`, `BecomeLeader`, `CallVote`, `HandleVoteResponse`, `SendBeginQuorumEpoch`, `HandleBeginQuorumEpoch`, `CallFetch`, `HandleFetchResponse` (with strong fairness only on `StartElectionRipple` per server).
  - Non-protocol modeling guards (timer abstractions, stones-vs-ripples finiteness guards, no-op pruning, and fault/operator viability constraints) are explicitly annotated inline with `NOT PART OF THE PROTOCOL`.
  - Keeping simultaneous timer collisions (`SpuriousTimeout`, `DisruptiveBecomeCandidate`) as budgeted stones while non-colliding recovery elections are fair ripples makes the state space **finite** for exhaustive BFS safety and liveness verification.
- **KRaft implementation faithfulness (`org.apache.kafka.raft`):**
  - Leader HWM resets to `0` (`Optional.empty()`) on election/resignation until committing in the current epoch; followers enforce HWM monotonicity and forbid truncating below `hwm` (entering `"IllegalState"` on violation).
  - `RestartWithState` mirrors `QuorumState.initialize` from durable `(leader, voted_for, MembersOf)`: `leader = s -> Resigned`, `voted_for = s -> Candidate` (keeping self-vote), known voter leader `-> Follower`, otherwise `Unattached`.
  - `CommonResponseOutcome` ignores stale epochs / `UnknownLeader` before checking `HasConsistentLeader`; `HandleFetchResponse` sets `has_fetched = TRUE` on both `Ok` and `Diverging`; granting a standard `Vote` while `Prospective` resets `Prospective`'s election (`prospectiveAddVotedState`); `AddVoter` enforces `match_index[s][target] = Len(log[s])` (`isReplicaCaughtUp`).
  - **Not modeled:** `BeginQuorumEpochResponse` (retries are driven directly by `SendBeginQuorumEpoch`), `EndQuorumEpochRequest/Response` (graceful-resign optimization), `FetchSnapshotRequest/Response`, the epoch-start-offset cache (computed directly from the log), and KIP-853 composite disk IDs (crashes permanently transition to `"Dead"`).
  - Uses only standard TLA+ modules (`Integers`, `FiniteSets`, `Sequences`, `TLC`).

## Reading the Specification

Everything lives in the single self-contained file `kraft_kip_996.tla`, ordered from top to bottom as: constants/types/variables, `HELPERS`, `ACTIONS` (Stones then Ripples, each with a header comment block), `TYPE CORRECTNESS` / `INVARIANTS` / `LIVENESS`, and `INIT, NEXT and SPEC` at the very bottom. Starting at `Next`, `Stones`, and `Ripples` at the bottom is the fastest way to navigate to any individual action.

## Configurations

### Issue-Specific Verification Configs (Safety + Liveness)

| Config | Target Issue(s) | Spec & Key Parameters |
|---|---|---|
| `kip996_issue1_4_nondisruption.cfg` | **Issues #1 & #4** (partial partition livelock & isolated follower heal) | `FollowerPartitionSpec`, 3-node asym, `p=2`, `V={v1}`, checks `NoDisruptiveElection` + `ValuesEventuallyPosAcked` + `LeaderStabilizes` + `NoStuckTransientState` |
| `kip996_issue2_lease_deadlock.cfg` | **Issue #2** (4-node Pre-Vote lease vs `CheckQuorum` deadlock) | `NetworkFaultLivenessSpec`, 4-node sym (quorum 3/4), `p=1`, `V={}`, checks `LeaderStabilizes` + `NoStuckTransientState` |
| `kip996_issue3_asymmetric_prospective.cfg` | **Issue #3** (asymmetric visibility & `Prospective` discovery/exit) | `LivenessSpec`, 3-node asym, `p=1`, `V={v1}`, checks `LeaderStabilizes` + `ValuesEventuallyAcked` + `NoStuckTransientState` |

### General Stress & Reconfiguration Configs

| Config | Focus | Recommended Checker / Mode |
|---|---|---|
| `kip996_symmetric.cfg` | 3-node KIP-996 + symmetric links, `p=2`, `V={v1,v2}` | Exhaustive BFS safety + liveness (`warpspec`) |
| `kip996_asymmetric.cfg` | 3-node KIP-996 + asymmetric directed links, `p=2`, `V={v1,v2}`, `SYMMETRY` | Exhaustive BFS safety (`warpspec`) |
| `kip996_reconfig_bfs.cfg` | KIP-853 `RemoveVoter` (incl. leader self-removal) + KIP-996 | Fast exhaustive BFS safety + liveness (TLC or `warpspec`) |
| `kip996_asymmetric_p2_liveness.cfg` | 3-node KIP-996 + asymmetric links, `p=2`, multi-link cuts, `V={v1}` | Exhaustive BFS safety + liveness (`warpspec --spill`) |
| `kip996_asymmetric_p2_safety.cfg` | 3-node KIP-996 + asymmetric links, `p=2`, `V={v1}`, `SYMMETRY` | Exhaustive BFS safety (`warpspec`) |
| `kip996_4node_safety.cfg` | 4-node KIP-996 (even quorum 3/4), `p=1`, multi-link drops (`L--F1--{F2,F3}` + isolation), `SYMMETRY` | Exhaustive BFS safety (`warpspec`) |
| `kip996_reconfig.cfg` | 4-node KIP-996 + `AddVoter` + `RemoveVoter` + perturbations | Large BFS (`warpspec --compact ... --spill ...`) or simulation |
| `kip996_safety_large.cfg` | 5-node asymmetric + 2 adds + 2 removes + 3 perturbations + `SYMMETRY` | Simulation (`warpspec --simulate` or TLC `-simulate`) |

## Running TLC

Because finite-budget perturbation models converge to quiescent states once all perturbations and writes settle, pass `-deadlock` (and `-lncheck final` for faster liveness checking):

```bash
java -XX:+UseParallelGC -Xmx8g -cp path/to/tla2tools.jar tlc2.TLC \
  -deadlock -cleanup -lncheck final -workers auto \
  -config kraft/kip_996/kip996_issue1_4_nondisruption.cfg \
  kraft/kip_996/kraft_kip_996.tla
```

For larger configs in simulation mode:

```bash
java -XX:+UseParallelGC -Xmx8g -cp path/to/tla2tools.jar tlc2.TLC \
  -deadlock -cleanup -simulate num=50000 -depth 150 -workers auto \
  -config kraft/kip_996/kip996_safety_large.cfg \
  kraft/kip_996/kraft_kip_996.tla
```

## Running warpspec

`kraft_kip_996.tla` uses flat uniform sentinel records, finite `TypeOK` bounds, and single-`IF` tail-recursive log scans so it lowers directly to `warpspec`'s CPU JIT for both safety and liveness (exact state-for-state parity with TLC).

Issue-specific exhaustive safety + liveness (e.g., 4-node Issue #2):

```bash
warpspec check kraft/kip_996/kraft_kip_996.tla \
  kraft/kip_996/kip996_issue2_lease_deadlock.cfg \
  --cpu --cpu-backend jit --no-deadlock \
  --cache-dir path/to/cache
```

Large exhaustive safety runs using compact fingerprints and disk spilling:

```bash
warpspec check kraft/kip_996/kraft_kip_996.tla \
  kraft/kip_996/kip996_reconfig.cfg \
  --cpu --no-deadlock \
  --compact 1_500_000_000 --slots 2^25 \
  --spill path/to/spill --spill-ram 24G \
  --cache-dir path/to/cache
```

## Verification Results

All runs below checked all 8 safety invariants (`TypeOK`, `NoIllegalState`, `ElectionSafety`, `LogMatching`, `StateMachineSafety`, `LeaderCompleteness`, `Durability`, `ValidRolesAndStates`) plus all configured scenario invariants and upgraded liveness properties (`LeaderStabilizes`, `ValuesEventuallyAcked` / `ValuesEventuallyPosAcked`, `NoStuckTransientState`, `ReconfigurationNotStuck`), with **0 errors**:

### Exhaustive Safety + Liveness (BFS)

| Model | Key Parameters | Generated | Distinct | Depth | Checker & Time |
|---|---|---:|---:|---:|---|
| `kip996_issue1_4_nondisruption.cfg` | 3-node asym `FollowerPartitionSpec`, `p=2`, `V={v1}`, `NoDisruptiveElection` | 98,361 | 14,860 | 17 | `warpspec`: 0.24s search |
| `kip996_issue2_lease_deadlock.cfg` | 4-node sym `NetworkFaultLivenessSpec` (quorum 3/4), `p=1`, `V={}` | 152,454,263 | 20,197,261 | 71 | `warpspec`: 50.4s search (`--cpu-backend jit`) |
| `kip996_issue3_asymmetric_prospective.cfg` | 3-node asym `LivenessSpec`, `p=1`, `V={v1}` | 3,797,051 | 820,660 | 51 | `warpspec`: 1.40s search |
| `kip996_reconfig_bfs.cfg` | 3-node `RemoveVoter` (incl. leader), `V={v1}`, `ReconfigurationNotStuck` | 35,849 | 12,280 | 33 | `warpspec`: 15.8s (TLC: 2s) |
| 3-node `RemoveVoter` + partitions | 3-node sym `LivenessSpec`, `p=1`, `MaxRemoveReconfigs=1`, `V={}` | 3,058,031 | 673,651 | 67 | `warpspec`: 1.78s search (`--cpu-backend jit`) |
| 4-node `AddVoter` | 4-node (`3->4`), `MaxAddReconfigs=1`, `V={}` | 953 | 372 | 23 | TLC: 1s |

### Exhaustive Safety (BFS) & Simulation

| Model | Key Parameters | Generated | Distinct | Depth | Checker & Time |
|---|---|---:|---:|---:|---|
| `kip996_4node_safety.cfg` | 4-node (quorum 3/4), `DropServerLinks` (`L--F1--{F2,F3}` + isolation), `p=1`, `V={v1}`, 6x symm | 373,633,866 | 48,834,593 | 80 | `warpspec`: 12.4s search |
| `kip996_asymmetric_p2_safety.cfg` | 3-node asym, `DropServerLinks`+`PartitionCluster`, `p=2`, `V={v1}`, 2x symm | 801,969,485 | 143,111,285 | 87 | `warpspec`: 264.9s search |
| `kip996_safety_large.cfg` (sim) | 5-node asym, `DropServerLinks`+`PartitionCluster`, 2 adds + 2 removes, `p=3`, `V={v1,v2}` | — | — | 150 | `warpspec --simulate` / TLC `-simulate` |

### Mutation Tests (Confirming Each Issue Is Caught)

| Injected Bug | Config | Violation Caught |
|---|---|---|
| Remove `~p_hf0` (`has_fetched`) lease check in `CallVote` | `kip996_issue1_4_nondisruption.cfg` | `NoDisruptiveElection` violated in **5 states** (`s3` grants Pre-Vote despite active lease; `s2` bumps epoch to 2) |
| Bypass Pre-Vote in `FollowerFetchTimeout` (jump straight to `Candidate`, `epoch + 1`) | `kip996_issue1_4_nondisruption.cfg` | `NoDisruptiveElection` violated in **3 states** (partitioned follower bumps epoch to 2) |
| Disable `CheckQuorumResign` | `kip996_issue2_lease_deadlock.cfg` | `LeaderStabilizes` violated in **11.5 s** search (**18-state lasso** on `s1 -- s4 -- {s2, s3}` where `s4` holds `has_fetched = TRUE` and blocks `s2`/`s3` forever) |
| Suppress `lost_prev` exit out of `Prospective` | `kip996_issue3_asymmetric_prospective.cfg` | Liveness violated in **2.37 s** search (**8-state trace** stalling `s2` permanently in `Prospective`) |
