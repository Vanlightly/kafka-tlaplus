# KIP-853 (KRaft Reconfiguration) Specification (Pre-KIP-996, No Pre-Vote)

A self-contained TLA+ specification of Kafka KRaft implementing [KIP-853: KRaft Controller Membership Changes](https://cwiki.apache.org/confluence/display/KAFKA/KIP-853%3A+KRaft+Controller+Membership+Changes) **without KIP-996 Pre-Vote**, built as a direct structural twin of [`kraft/kip_996`](../kip_996/README.md) and compatible with both **TLC** and **warpspec**.

Because `kraft_kip_853.tla` matches `kraft/kip_996/kraft_kip_996.tla` in architecture, fault model, invariants, liveness properties, and inline `NOT PART OF THE PROTOCOL` annotations, the two specs can be diffed directly — and the exact election-disruption and liveness failures solved by KIP-996 Pre-Vote can be reproduced side-by-side.

## Exact Differences from `kraft/kip_996`

- **No `Prospective` state or `PreVote` phase:** On fetch or election timeout (`FollowerFetchTimeout`, `ElectionTimeout`, `SpuriousTimeout`), a voter jumps straight to `Candidate` at **`epoch + 1`** and votes for itself.
- **No `has_fetched` follower leader lease:** A peer receiving `VoteRequest(req_ep)` with `req_ep > epoch[peer]` unconditionally bumps its durable `epoch` to `req_ep` and steps down to `Unattached`, even if it is an active `Leader` or a healthy `Follower` of an active leader.
- **No `ConcludePreVote` or `DisruptiveBecomeCandidate` actions:** `CallVote` and `HandleVoteResponse` handle only standard binding votes.
- **Optional `MaxEpoch` constant (`NOT PART OF THE PROTOCOL`):**
  - `MaxEpoch = 0` leaves `epoch` unbounded, directly exposing KIP-853's unbounded epoch-inflation livelock under partitions (while still remaining finite when `MaxPerturbations = 0` and logs agree).
  - `MaxEpoch > 0` caps `Candidate` epoch increments at `MaxEpoch` so exhaustive BFS safety checking terminates cleanly under partitions.

## Liveness & Disruption Issues Reproduced (Fixed by KIP-996 Pre-Vote)

Every failure config below reproduces a genuine KIP-853 failure on the exact same scenario model where [`kraft/kip_996`](../kip_996/README.md) passes exhaustively with 0 errors:

1. **Issue #1 — Permanent Partial Partition Livelock (`L -- F2 -- F1`, `kip853_issue1_partial_partition_livelock.cfg`):**
   - *Scenario:* `PartialPartitionSpec` cuts only `s1 -x- s2` (`s1 -- s3 -- s2`, `MaxPerturbations = 1`, `MaxEpoch = 0`, `Value = {}`). `{s1, s3}` still forms a healthy 2/3 majority.
   - *Failure reproduced:* `s2` times out to `Candidate(epoch 2)`, disrupts `s3`, and takes leadership; `s1` then loses quorum and repeatedly bumps `epoch` (`3 -> 4 -> 5 -> 6 -> 7`), forcing `s3` to step down on every cycle and blowing past `MaxEpochType` in **22 states** (`TypeOK` violation — unbounded election livelock). In `kip_996`, `epoch` stays `1` forever.

2. **Issue #1 — Client Write Availability Failure (`ValuesEventuallyPosAcked`, `kip853_issue1_write_liveness.cfg`):**
   - *Scenario:* `PartialPartitionSpec` (`s1 -- s3 -- s2`, `MaxPerturbations = 1`, `Value = {v1}`, `MaxEpoch = 4`).
   - *Failure reproduced:* Even though `InitLeader` (`s1`) keeps its healthy majority `{s1, s3}` throughout, `s2`'s disruptive `VoteRequest` forces `s3` to step down and `s1` to resign and `NegAck` pending write `v1`, **violating liveness property `ValuesEventuallyPosAcked`** (and `LeaderNeverStepsDown` / `NoDisruptiveElection`). In `kip_996`, `ValuesEventuallyPosAcked` passes exhaustively.

3. **Issue #4 — Disruptive Isolated Follower on Heal & Stuck `Candidate` (`kip853_issue4_isolated_follower_heal.cfg`):**
   - *Scenario:* `IsolatedFollowerSpec` completely isolates one follower (`{s2} | {s1, s3}`) while `InitLeader` keeps `{s1, s3}` (`MaxPerturbations = 1`, `Value = {v1}`, `MaxEpoch = 4`).
   - *Failures reproduced:*
     - When `HealLink` restores connectivity, `s2` arrives with an inflated `epoch` (`>= 2`) and forces healthy `s1` to step down and `NegAck` `v1`, **violating liveness `ValuesEventuallyPosAcked`** in **12 states** (and `LeaderNeverStepsDown`).
     - If the isolation never heals, `s2` loops `Candidate(2) -> Candidate(3) -> ...` forever and never exits `"Candidate"`, violating `NoStuckTransientState` (whereas in `kip_996` an isolated voter cleanly exits `Prospective` back to `Follower`/`Unattached` without bumping `epoch`).

4. **Direct Mirror of KIP-996 Non-Disruption Check (`kip853_issue1_4_nondisruption.cfg`):**
   - Identical parameters to `kip_996/kip996_issue1_4_nondisruption.cfg` (`FollowerPartitionSpec`, 3-node asymmetric, `p=2`, `V={v1}`, `MaxEpoch = 0`). Fails **`NoDisruptiveElection` in 3 states** (vs. 14,860 distinct states, 0 errors in `kip_996`).

5. **Lagging Follower Epoch Runaway After Leader Self-Removal (`kip853_reconfig_bfs.cfg` note):**
   - Even with `MaxPerturbations = 0` (zero partitions), if `Value = {v1}` is enabled alongside `RemoveVoter(s1, s1)` (shrinking `{s1, s2, s3} -> {s2, s3}`), a follower (`s3`) that missed uncommitted `v1` while `s2` fetched it can repeatedly time out as `Candidate` and bump `s2`'s epoch (`2 -> 3 -> 4 -> 5 -> 6 -> ...`) on every rejected `VoteRequest`. In `kip_996`, `s3`'s rejected `PreVote` never bumps `s2`'s epoch and `s2` elects cleanly at epoch 2.

## Roles, State Transitions & KIP-853 Reconfiguration

### Voter vs. Observer Roles & State Transitions
A KRaft server is a **Voter** if it is contained in `MembersOf(s)` (the member set of the last `VotersCommand` in its log), and an **Observer** otherwise (either freshly started via `StartNewServer` or removed by a `VotersCommand`). Voters are full Raft participants; observers only fetch and cannot initiate elections, though an observer still responds to `Vote` requests because another server's older or uncommitted configuration may still include it.

State transitions (mirroring Kafka's pre-KIP-996 [`QuorumState.java`](https://github.com/apache/kafka/blob/trunk/raft/src/main/java/org/apache/kafka/raft/QuorumState.java); note that KRaft's `Voted` state is represented as `Unattached` with `voted_for # Nil`):

```text
Unattached -> Unattached (higher epoch, or granting a vote sets voted_for)
           -> Candidate  (ElectionTimeout -> increments epoch)
           -> Follower   (discover leader at >= epoch)
Follower   -> Unattached (higher epoch, or ObserverFetchTimeout for observers)
           -> Candidate  (FollowerFetchTimeout for voters -> increments epoch)
           -> Follower   (discover leader at > epoch)
Candidate  -> Leader     (vote quorum won -> appends LeaderChange)
           -> Candidate  (ElectionTimeout -> increments epoch)
           -> Follower   (leader discovered at >= epoch)
           -> Unattached (higher epoch)
Leader     -> Resigned   (CheckQuorumResign, SpuriousLeaderResign, self-removal commit, or restart)
           -> Unattached (higher epoch)
           -> Follower   (leader discovered at > epoch)
Resigned   -> Unattached (ResignedTimeout -> increments epoch, or higher epoch)
           -> Follower   (leader discovered at > epoch)
```

### One-at-a-Time Reconfiguration Mechanics
KRaft implements Raft's single-server membership change ([Raft PhD thesis](https://web.stanford.edu/~ouster/cgi-bin/papers/OngaroPhD.pdf)) rather than Joint Consensus, restricting reconfigurations to one uncommitted `VotersCommand` at a time (`ConfigCommitted(s)`):
- **Commit-in-current-epoch requirement:** A leader may append `AddVoter` or `RemoveVoter` only after committing an entry in its current epoch (`LeaderHasCommittedInCurrentEpoch(s)`), preventing the [single-server reconfiguration safety bug](https://groups.google.com/g/raft-dev/c/t4xj6dJTP6E).
- **Immediate activation & rollback:** As soon as a server appends or fetches a `VotersCommand`, it switches `voters[s]` immediately to the new member set — and reverts to the prior configuration if a leader election later truncates that uncommitted entry.
- **Adding a voter (`AddVoter`):** A new server joins as an `Unattached` observer (`StartNewServer`), discovers the leader, and catches up its log first. Once `match_index[s][target] = Len(log[s])` (`isReplicaCaughtUp`), the leader appends `VotersCommand` adding `target`; `target` becomes a voter as soon as it fetches that entry.
- **Removing a voter & observer-leader self-removal (`RemoveVoter`):**
  - If the leader removes **itself**, it immediately becomes an observer (`s \notin MembersOf(s)`) yet continues operating as `Leader` (without counting itself in HWM quorums) so voters in the new configuration can keep fetching and commit the removal. As soon as `CommitsSelfRemoval` fires in `CallFetch`, the leader resigns (`state = "Resigned"`).
  - If a non-leader follower is removed, the leader still accepts its fetches until it receives the `VotersCommand` (after which it switches to observer); blocking fetches from a not-yet-caught-up removed follower can otherwise stall commit progress.

## Safety & Liveness Properties

### Safety Invariants
- **`TypeOK`:** Finite type bounds on all variables plus `hwm[s] <= Len(log[s]) <= MaxLogLen`.
- **`NoIllegalState`:** No server hits a leadership-consistency (`HasConsistentLeader`) or HWM-monotonicity assertion failure.
- **`ElectionSafety`:** At most one leader is recognized by alive servers in any epoch.
- **`LogMatching`:** Full Raft Log Matching (including uncommitted entries).
- **`StateMachineSafety`:** All alive servers agree on every committed entry up to their common `hwm`.
- **`LeaderCompleteness`:** Every `PosAcked` value exists in every non-stale leader's log.
- **`Durability`:** Every `PosAcked` value exists on at least one live voter.
- **`ValidRolesAndStates`:** Cached `voters[s]` equals `MembersOfLog(log[s])` and role/quorum fields stay consistent.
- **`NoDisruptiveElection` / `LeaderNeverStepsDown`:** Scenario invariants for `FollowerPartitionSpec` / `IsolatedFollowerSpec` (hold under KIP-996; violated in KIP-853).

### Liveness Properties
- **`LeaderStabilizes` (`<>[]FunctionalLeaderExists`):** Once finite perturbations settle, a functional leader (committed in its current epoch with a connected quorum of same-epoch followers) stays elected permanently.
- **`ValuesEventuallyAcked` / `ValuesEventuallyPosAcked`:** Pending client writes eventually receive an acknowledgement (or strictly `PosAcked` under follower-only partitions).
- **`NoStuckTransientState`:** Every server eventually exits `Candidate` and `Resigned` (violated in KIP-853 for an isolated voter looping in `Candidate`).
- **`ReconfigurationNotStuck` (`<>[]ConfigSettled(cid)`):** Every reconfiguration command stabilizes as committed across all connected members of the functional leader or absent from all of them.

## Scope & Reading the Specification

- **Not modeled:** `BeginQuorumEpochResponse` (retries are driven directly by `SendBeginQuorumEpoch`), `EndQuorumEpochRequest/Response` (graceful-resign optimization), `FetchSnapshotRequest/Response`, the epoch-start-offset cache (computed directly from the log), and KIP-853 composite disk IDs (crashes permanently transition to `"Dead"`).
- **Non-protocol guards:** All timer abstractions, stones-vs-ripples finiteness guards, no-op pruning, `MaxEpoch` bounds, and fault/operator viability constraints are explicitly annotated inline with `NOT PART OF THE PROTOCOL`.
- **Reading the file:** Everything lives in the single self-contained file `kraft_kip_853.tla`, ordered from top to bottom as: constants/types/variables, `HELPERS`, `ACTIONS` (Stones then Ripples, each with a header comment block), `TYPE CORRECTNESS` / `INVARIANTS` / `LIVENESS`, and `INIT, NEXT and SPEC` at the very bottom. Start at `Next`, `Stones`, and `Ripples` at the bottom to jump directly to any action.

## Configurations

### Failure-Reproduction Configs (Expected to Fail — Demonstrating What Pre-Vote Fixes)

| Config | Target Issue | Spec & Parameters | Failure Reproduced |
|---|---|---|---|
| `kip853_issue1_partial_partition_livelock.cfg` | **Issue #1** (unbounded partial-partition livelock) | `PartialPartitionSpec`, 3-node sym, `p=1`, `V={}`, `MaxEpoch=0` | `TypeOK` violated at state 22 (`epoch = 7` on `s1 -- s3 -- s2`) |
| `kip853_issue1_write_liveness.cfg` | **Issue #1** (write `NegAck` liveness failure) | `PartialPartitionSpec`, 3-node sym, `p=1`, `V={v1}`, `MaxEpoch=4` | Liveness `ValuesEventuallyPosAcked` violated (19 states; `v1` `NegAcked`) |
| `kip853_issue4_isolated_follower_heal.cfg` | **Issue #4** (isolated follower heal + stuck `Candidate`) | `IsolatedFollowerSpec`, 3-node sym, `p=1`, `V={v1}`, `MaxEpoch=4` | Liveness `ValuesEventuallyPosAcked` violated on heal (12 states) |
| `kip853_issue1_4_nondisruption.cfg` | **Issues #1 & #4** (mirror of `kip996_issue1_4_nondisruption.cfg`) | `FollowerPartitionSpec`, 3-node asym, `p=2`, `V={v1}`, `MaxEpoch=0` | `NoDisruptiveElection` violated in **3 states** |

### Passing Verification Configs (Safety + Reconfiguration Liveness)

| Config | Focus | Key Parameters |
|---|---|---|
| `kip853_reconfig_bfs.cfg` | KIP-853 `RemoveVoter` (incl. leader self-removal), safety + liveness | 3-node sym, `LivenessSpec`, `p=0`, `V={}`, `MaxEpoch=0` |
| `kip853_symmetric_safety.cfg` | 3-node KIP-853 + symmetric faults, safety | `Spec`, `p=2`, `V={v1,v2}`, `MaxEpoch=4`, `SYMMETRY SymmServers` |
| `kip853_asymmetric_safety.cfg` | 3-node KIP-853 + asymmetric directed faults, safety | `Spec`, `p=2`, `V={v1}`, `MaxEpoch=4`, `SYMMETRY SymmServers` |
| `kip853_4node_safety.cfg` | 4-node KIP-853 (even quorum 3/4), safety | `Spec`, `p=1`, `V={v1}`, `MaxEpoch=3`, `SYMMETRY SymmServers` |
| `kip853_reconfig.cfg` | 4-node `AddVoter` + `RemoveVoter` + perturbations, safety | `Spec`, `p=1`, `Add=1`, `Remove=1`, `V={v1}`, `MaxEpoch=6` |
| `kip853_safety_large.cfg` | 5-node asymmetric + 2 adds + 2 removes + `p=3`, simulation safety | `Spec`, `MaxEpoch=10`, `SYMMETRY SymmServers` |

## Running warpspec & TLC

Reproduce Issue #1 liveness failure (`ValuesEventuallyPosAcked`) in seconds:

```bash
warpspec check kraft/kip_853/kraft_kip_853.tla \
  kraft/kip_853/kip853_issue1_write_liveness.cfg \
  --cpu --no-deadlock
```

Run exhaustive safety verification with compact fingerprints and disk spilling:

```bash
warpspec check kraft/kip_853/kraft_kip_853.tla \
  kraft/kip_853/kip853_4node_safety.cfg \
  --cpu --no-deadlock \
  --compact 100_000_000 --slots 2^25 \
  --spill path/to/spill --spill-ram 16G
```

Run with TLC:

```bash
java -XX:+UseParallelGC -Xmx8g -cp path/to/tla2tools.jar tlc2.TLC \
  -deadlock -cleanup -lncheck final -workers auto \
  -config kraft/kip_853/kip853_reconfig_bfs.cfg \
  kraft/kip_853/kraft_kip_853.tla
```

## Verification Results (`warpspec`)

### Failure-Reproduction Runs (Expected Violations)

| Config | Violation Caught | Time |
|---|---|---|
| `kip853_issue1_4_nondisruption.cfg` | `NoDisruptiveElection` violated in **3 states** (`s2` bumps epoch to 2) | <1s |
| `kip853_issue1_partial_partition_livelock.cfg` | `TypeOK` violated in **22 states** (`epoch` reaches 7 on `s1 -- s3 -- s2` with `p=1`) | <1s |
| `kip853_issue1_write_liveness.cfg` | Liveness **`ValuesEventuallyPosAcked`** violated in **19 states** (`v1` `NegAcked` on `s1 -- s3 -- s2`) | 1.16s search |
| `kip853_issue4_isolated_follower_heal.cfg` | Liveness **`ValuesEventuallyPosAcked`** violated in **12 states** (isolated `s2` disrupts `s1` on heal) | 1.95s search |

### Passing Verification Runs (0 Errors)

All runs below checked all 8 safety invariants (`TypeOK`, `NoIllegalState`, `ElectionSafety`, `LogMatching`, `StateMachineSafety`, `LeaderCompleteness`, `Durability`, `ValidRolesAndStates`) plus all configured liveness properties:

| Model | Key Parameters | Generated | Distinct | Depth | Checker & Time |
|---|---|---:|---:|---:|---|
| `kip853_reconfig_bfs.cfg` | 3-node `RemoveVoter` (incl. leader), `LivenessSpec`, `p=0`, `MaxEpoch=0` | 3,487 | 1,368 | 26 | `warpspec`: 1.60s |
| `kip853_asymmetric_safety.cfg` | 3-node asym, `p=2`, `V={v1}`, `MaxEpoch=4`, 2x symm | 331,605,430 | 52,438,866 | 50 | `warpspec`: 7.56s search |
| `kip853_4node_safety.cfg` | 4-node sym (quorum 3/4), `p=1`, `V={v1}`, `MaxEpoch=3`, 6x symm | 535,827,976 | 73,101,540 | 61 | `warpspec`: 15.5s search |
| `kip853_symmetric_safety.cfg` | 3-node sym, `p=2`, `V={v1,v2}`, `MaxEpoch=4`, 2x symm | 1,126,052,913 | 171,964,871 | 55 | `warpspec`: 23.4s search |
| `kip853_4node_safety.cfg` (`MaxEpoch=5`, partial) | 4-node sym, `p=1`, `V={v1}`, `MaxEpoch=5`, 6x symm (64 GiB cap) | 83,749,594,279 | 10,144,664,933 | 46+ | `warpspec`: 0 errors before 64 GiB cap (vs. 48.8M total in `kip_996`) |
