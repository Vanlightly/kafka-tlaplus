---------------------------- MODULE kraft_kip_996 ----------------------------
(*
    Kafka KRaft specification: KIP-996 (Pre-Vote) + KIP-853 (Reconfiguration).

    Models:
      * 2-step non-atomic RPCs (Direct Call -> Async Bounded Response Slot)
        plus a 1-slot buffer per (leader, peer) for BeginQuorumEpoch.
      * Link-level connectivity (symmetric or asymmetric toggle) with
        per-server multi-link drops (DropServerLinks) and multi-server cuts
        (PartitionCluster). Every link drop and permanent crash preserves an
        electable quorum, while HealLink has no fairness so survivable
        partial partitions may persist indefinitely.
      * Strict "control the stones, not the ripples" liveness discipline:
        perturbations are budgeted and unfair; protocol recovery actions are
        unbudgeted and fair, yielding a finite state space for exhaustive
        BFS safety and liveness checking.
      * KIP-853 dynamic reconfiguration toggleable via MaxAddReconfigs and
        MaxRemoveReconfigs.
*)

EXTENDS Integers, FiniteSets, Sequences, TLC

CONSTANTS
    Server,              \* Set of all server IDs (e.g. {s1, s2, s3} or {s1..s4})
    InitVoters,          \* Initial voting cluster (subset of Server)
    InitLeader,          \* Initial leader in InitVoters
    Value,               \* Set of client values
    Nil,                 \* Model value representing absence (comparable with any type in TLC)
    MinClusterSize,      \* Minimum voters allowed after RemoveVoter
    MaxClusterSize,      \* Maximum voters allowed after AddVoter
    SymmetricLinks,      \* TRUE: link drops/heals update both directions
                         \* FALSE: directed (asymmetric) link drops/heals
    MaxPerturbations,    \* Unified budget for perturbation "stones"
    MaxAddReconfigs,     \* 0 disables AddVoter reconfiguration (and StartNewServer)
    MaxRemoveReconfigs   \* 0 disables RemoveVoter reconfiguration

ASSUME InitVoters \subseteq Server
ASSUME InitLeader \in InitVoters
ASSUME MinClusterSize \in Nat /\ MaxClusterSize \in Nat
ASSUME MinClusterSize >= 1 /\ MinClusterSize <= MaxClusterSize
ASSUME Cardinality(InitVoters) >= MinClusterSize
ASSUME Cardinality(InitVoters) <= MaxClusterSize
ASSUME SymmetricLinks \in BOOLEAN
ASSUME MaxPerturbations \in Nat
ASSUME MaxAddReconfigs \in Nat /\ MaxRemoveReconfigs \in Nat

States == {
    "NotStarted", "Unattached", "Follower", "Prospective",
    "Candidate", "Leader", "Resigned", "Dead", "IllegalState"
}

Commands == {
    "VotersCommand", "LeaderChange", "Append"
}

Errors == {
    "InvalidRequest", "FencedLeaderEpoch", "NotLeader", "UnknownLeader"
}

FetchResults == {"None", "Ok", "Diverging", "NotOk"}

\* Finite type bounds for warpspec / TypeOK (not protocol caps: if any reachable
\* state ever exceeds a bound, TLC fails TypeOK and warpspec exits 75 with
\* encoding_overflow rather than silently truncating).
ReconfigEnabled == MaxAddReconfigs + MaxRemoveReconfigs > 0
VotersType      == IF ReconfigEnabled THEN SUBSET Server ELSE {InitVoters, {}}
LogMembersType  == IF ReconfigEnabled THEN SUBSET Server ELSE {{}}
MaxConfigId     == 1 + MaxAddReconfigs + MaxRemoveReconfigs
MaxEpochType    == 4 + 2 * MaxPerturbations + MaxAddReconfigs + MaxRemoveReconfigs
MaxLogLen       == 1 + Cardinality(Value) + MaxAddReconfigs + MaxRemoveReconfigs + (MaxEpochType \div 2 + 2)

\* Uniform log entry record schema
LogEntry == [
    cmd     : Commands,
    epoch   : 1..MaxEpochType,
    value   : Value \cup {Nil},
    id      : 0..MaxConfigId,
    members : LogMembersType
]

MkInitEntry(ms)             == [cmd |-> "VotersCommand", epoch |-> 1,  value |-> Nil, id |-> 1, members |-> IF ReconfigEnabled THEN ms ELSE {}]
MkLeaderChange(ep)          == [cmd |-> "LeaderChange",  epoch |-> ep, value |-> Nil, id |-> 0, members |-> {}]
MkAppend(ep, v)             == [cmd |-> "Append",        epoch |-> ep, value |-> v,   id |-> 0, members |-> {}]
MkVotersCommand(ep, i, ms)  == [cmd |-> "VotersCommand", epoch |-> ep, value |-> Nil, id |-> i, members |-> ms]

DummyEntry == MkInitEntry(InitVoters)

FetchResType == [
    source         : Server,
    epoch          : 0..MaxEpochType,
    leader         : Server \cup {Nil},
    result         : FetchResults,
    error          : Errors \cup {Nil},
    fetch_offset   : 1..(MaxLogLen + 1),
    has_entry      : BOOLEAN,
    entry          : LogEntry,
    hwm            : 0..MaxLogLen,
    div_epoch      : 0..MaxEpochType,
    div_end_offset : 0..(MaxLogLen + 1)
]

NoFetchRes == [
    source         |-> InitLeader,
    epoch          |-> 0,
    leader         |-> Nil,
    result         |-> "None",
    error          |-> Nil,
    fetch_offset   |-> 1,
    has_entry      |-> FALSE,
    entry          |-> DummyEntry,
    hwm            |-> 0,
    div_epoch      |-> 0,
    div_end_offset |-> 0
]

VoteResType == [
    active   : BOOLEAN,
    epoch    : 0..MaxEpochType,
    leader   : Server \cup {Nil},
    granted  : BOOLEAN,
    pre_vote : BOOLEAN,
    error    : Errors \cup {Nil}
]

NoVoteRes == [
    active   |-> FALSE,
    epoch    |-> 0,
    leader   |-> Nil,
    granted  |-> FALSE,
    pre_vote |-> FALSE,
    error    |-> Nil
]

VARIABLES
    \* Per-server KRaft protocol state
    state,          \* [Server -> States]
    epoch,          \* [Server -> Nat]                 (durable)
    leader,         \* [Server -> Server \cup {Nil}]   (durable)
    voted_for,      \* [Server -> Server \cup {Nil}]   (durable)
    log,            \* [Server -> Seq(LogEntry)]       (durable)
    hwm,            \* [Server -> Nat]                 (volatile; 0 on restart)
    voters,         \* [Server -> SUBSET Server]       (cached MembersOfLog(log[s]); checked by invariant)
    has_fetched,    \* [Server -> BOOLEAN]             (volatile; leader lease)
    votes_granted,  \* [Server -> SUBSET Server]       (volatile; Prospective/Candidate)
    vote_asked,     \* [Server -> SUBSET Server]       (volatile; peers called in round)
    match_index,    \* [Server -> [Server -> Nat]]     (volatile; leader follower offsets)
    pending_ack,    \* [Server -> SUBSET Value]        (volatile; leader uncommitted writes)

    \* Network connectivity & bounded async buffers (no global message bag)
    can_reach,      \* [Server -> SUBSET Server]       (b \in can_reach[a] <=> link a -> b up)
    fetch_res,      \* [Server -> FetchResType]        (result = "None" when empty)
    vote_res,       \* [Server -> [Server -> VoteResType]] (active = FALSE when empty)
    bqe_buf,        \* [Server -> [Server -> Nat \cup {Nil}]] (1 slot per (leader, peer))

    \* Client write tracking (for invariants and ValuesEventuallyAcked)
    val_status,     \* [Value -> {"NotSent", "Pending", "PosAcked", "NegAcked"}]

    \* Perturbation & workload budgets ("stones" only)
    perturb_ctr,    \* Nat: total perturbation stones taken
    reconfig_ctrs   \* [add |-> Nat, remove |-> Nat, next_id |-> Nat]

quorumVars  == <<state, epoch, leader, voted_for, has_fetched, votes_granted, vote_asked>>
logVars     == <<log, hwm, voters>>
leaderVars  == <<match_index, pending_ack>>
netVars     == <<can_reach, fetch_res, vote_res, bqe_buf>>
budgetVars  == <<perturb_ctr, reconfig_ctrs>>
vars        == <<quorumVars, logVars, leaderVars, netVars, val_status, budgetVars>>

\* Symmetry sets (use only for safety checking, NOT with liveness properties!)
\* Note: warpspec does not support SYMMETRY that permutes elements inside a sequence
\* wider than 64 bits (Lay::Wide). When ReconfigEnabled = FALSE, LogEntry contains no
\* Server values, so SymmServers works for any Value set and log length up to 128 bits,
\* whereas SymmSafety (which also permutes Value) only works in warpspec when |Value| <= 1
\* or log[s] fits within 64 bits.
SymmServers ==
    Permutations(InitVoters \ {InitLeader})
    \union Permutations(Server \ InitVoters)

SymmSafety ==
    SymmServers \union Permutations(Value)

\* ****************************************************
\* HELPERS
\* ****************************************************

Min2(a, b) == IF a <= b THEN a ELSE b

ZeroMatchMap == [p \in Server |-> 0]
EmptyVoteRow == [p \in Server |-> NoVoteRes]

AliveServers == { s \in Server : state[s] \notin {"NotStarted", "Dead", "IllegalState"} }

CanReach(a, b) == b \in can_reach[a]
Connected(a, b) == b \in can_reach[a] /\ a \in can_reach[b]

MajorityCount(S) == (Cardinality(S) \div 2) + 1
IsQuorum(Q, members) == Q \subseteq members /\ Cardinality(Q) * 2 > Cardinality(members)

\* Log & configuration helpers (config is derived from log + hwm, never out of sync)
LastEpoch(l) == IF Len(l) = 0 THEN 0 ELSE l[Len(l)].epoch

CompareLog(off1, ep1, off2, ep2) ==
    CASE ep1 > ep2 -> 1
      [] ep1 = ep2 /\ off1 > off2 -> 1
      [] ep1 = ep2 /\ off1 = off2 -> 0
      [] OTHER -> -1

LogAtLeastAsUpToDate(s1, s2) ==
    CompareLog(Len(log[s1]), LastEpoch(log[s1]), Len(log[s2]), LastEpoch(log[s2])) >= 0

IsConfigEntry(entry) == entry.cmd = "VotersCommand"

RECURSIVE LastConfigIdx(_, _)
LastConfigIdx(l, i) ==
    IF i = 0 \/ IsConfigEntry(l[i]) THEN i ELSE LastConfigIdx(l, i - 1)

MembersOfLog(l) ==
    IF ~ReconfigEnabled
    THEN IF Len(l) = 0 THEN {} ELSE InitVoters
    ELSE LET idx == LastConfigIdx(l, Len(l))
         IN IF idx = 0 THEN {} ELSE l[idx].members

MembersOf(s) == voters[s]

ConfigCommitted(s) ==
    IF ~ReconfigEnabled
    THEN hwm[s] >= 1
    ELSE hwm[s] >= 1 /\ \A i \in 1..Len(log[s]) : IsConfigEntry(log[s][i]) => i <= hwm[s]

IsVoter(s)    == s \in AliveServers /\ s \in MembersOf(s)
IsObserver(s) == s \in AliveServers /\ s \notin MembersOf(s)

\* Log truncation & fetch position helpers (linear backward scans, no quadratic CHOOSE)
RECURSIVE EndOffsetIdx(_, _, _)
EndOffsetIdx(l, target_ep, i) ==
    IF i = 0 \/ l[i].epoch <= target_ep THEN i ELSE EndOffsetIdx(l, target_ep, i - 1)

EndOffsetForEpoch(l, target_ep) ==
    LET idx == EndOffsetIdx(l, target_ep, Len(l))
    IN IF idx = 0 THEN [offset |-> 0, epoch |-> 0]
       ELSE [offset |-> idx, epoch |-> l[idx].epoch]

ValidFetchPosition(l, fetch_offset, last_fetched_epoch) ==
    \/ fetch_offset = 1
    \/ LET end == EndOffsetForEpoch(l, last_fetched_epoch)
       IN /\ fetch_offset <= end.offset + 1
          /\ last_fetched_epoch = end.epoch

RECURSIVE HighestCommonIdx(_, _, _, _)
HighestCommonIdx(l, max_off, max_ep, i) ==
    IF i = 0 \/ l[i].epoch < max_ep \/ (l[i].epoch = max_ep /\ i <= max_off)
    THEN i
    ELSE HighestCommonIdx(l, max_off, max_ep, i - 1)

TruncateLog(l, div_end_offset, div_epoch) ==
    LET idx == HighestCommonIdx(l, div_end_offset - 1, div_epoch, Len(l))
    IN IF idx = 0 THEN <<>> ELSE SubSeq(l, 1, idx)

LeaderHasCommittedInCurrentEpoch(s) ==
    \E i \in 1..Len(log[s]) : log[s][i].epoch = epoch[s] /\ hwm[s] >= i

\* Electability, quorum, and leadership consistency helpers

\* NOT PART OF THE PROTOCOL (fault-model / operator viability constraint):
\* True if configuration `ms` has at least one live voter bidirectionally connected
\* to a majority of `ms` under `reach`.
ConfigHasConnectedQuorum(ms, reach, alive) ==
    \E m \in ms :
        /\ m \in alive
        /\ IsQuorum({ q \in ms :
                          q \in alive /\ (q = m \/ (q \in reach[m] /\ m \in reach[q])) },
                    ms)

\* NOT PART OF THE PROTOCOL (fault-model viability constraint):
\* True if server s (a live voter) can bidirectionally reach a majority of its
\* configuration's live voters whose logs are <= log[s], under reachability `reach`.
CanWinElectionUnder(s, reach, alive) ==
    LET members == MembersOf(s)
        voters_ok == { m \in members :
                         /\ m \in alive
                         /\ (m = s \/ (m \in reach[s] /\ s \in reach[m]))
                         /\ LogAtLeastAsUpToDate(s, m) }
    IN /\ s \in alive
       /\ s \in members
       /\ IsQuorum(voters_ok, members)

\* NOT PART OF THE PROTOCOL (fault-model viability constraint):
\* True if at least one live voter can win an election under `reach`.
\* Enforced by ApplyLinkDrop and CrashLoseState because HealLink has no fairness.
ClusterCanElect(reach, alive) ==
    \E s \in alive : CanWinElectionUnder(s, reach, alive)

\* Checks KRaft's QuorumState leadership consistency assertion (KafkaRaftClient.hasConsistentLeader).
\* Invoked only after ignoring stale epochs (res_epoch < epoch[s] or UnknownLeader).
HasConsistentLeader(s, res_leader, res_epoch) ==
    IF res_leader = s
    THEN state[s] = "Leader"
    ELSE \/ res_epoch # epoch[s]
         \/ res_leader = Nil
         \/ leader[s] = Nil
         \/ leader[s] = res_leader

\* Compute new HWM on leader s given updated follower match offsets (linear backward scan).
OffsetAgreed(s, members, new_match, i) ==
    IsQuorum((IF s \in members THEN {s} ELSE {}) \union { m \in members : new_match[m] >= i }, members)

RECURSIVE NewHwmRec(_, _, _, _)
NewHwmRec(s, members, new_match, i) ==
    IF i <= hwm[s] \/ log[s][i].epoch # epoch[s] \/ OffsetAgreed(s, members, new_match, i)
    THEN i
    ELSE NewHwmRec(s, members, new_match, i - 1)

NewHwm(s, new_match) ==
    LET idx == NewHwmRec(s, MembersOf(s), new_match, Len(log[s]))
    IN IF idx <= hwm[s] \/ log[s][idx].epoch # epoch[s] THEN hwm[s] ELSE idx

\* True if advancing hwm to new_hwm commits a RemoveVoter that removed leader s from its latest voter set.
CommitsSelfRemoval(s, new_hwm) ==
    /\ MaxRemoveReconfigs > 0
    /\ s \notin MembersOf(s)
    /\ \A i \in 1..Len(log[s]) : IsConfigEntry(log[s][i]) => i <= new_hwm

\* NOT PART OF THE PROTOCOL (RPC/election timeout abstraction):
\* Peeks at global CanReach, AliveServers, and vote_res[s][p].active to detect
\* unreachable peers and silently dropped responses without modeling per-RPC timers
\* (in real KRaft, EpochElection.isVoteRejected only counts received rejections;
\* unreachable peers and dropped responses wait for electionTimeout).
PotentialVotesWith(s, members, cleared_peer, grants) ==
    LET pending == { p \in members : p # cleared_peer /\ vote_res[s][p].active }
        unasked == { p \in members \ vote_asked[s] :
                        CanReach(s, p) /\ p \in AliveServers }
    IN grants \union pending \union unasked

PotentialVotes(s, members) == PotentialVotesWith(s, members, Nil, votes_granted[s])

\* Common state transition helper for incoming epoch / leader discovery (KafkaRaftClient.maybeHandleCommonResponse).
\* Returns a record of next-state quorum fields plus `handled`, `lost_lead`, and `transitioned`.
CommonResponseOutcome(s, res_leader, res_epoch, res_err) ==
    CASE res_epoch < epoch[s] \/ res_err = "UnknownLeader" ->
            [state |-> state[s], epoch |-> epoch[s], leader |-> leader[s],
             voted_for |-> voted_for[s], votes_granted |-> votes_granted[s],
             vote_asked |-> vote_asked[s], has_fetched |-> has_fetched[s],
             handled |-> TRUE, lost_lead |-> FALSE, transitioned |-> FALSE]
      [] ~HasConsistentLeader(s, res_leader, res_epoch) ->
            [state |-> "IllegalState", epoch |-> 0, leader |-> Nil,
             voted_for |-> Nil, votes_granted |-> {}, vote_asked |-> {},
             has_fetched |-> FALSE, handled |-> TRUE, lost_lead |-> (state[s] = "Leader"),
             transitioned |-> TRUE]
      [] res_epoch > epoch[s] ->
            LET next_st == IF res_leader # Nil /\ res_leader # s THEN "Follower" ELSE "Unattached"
                next_ld == IF next_st = "Follower" THEN res_leader ELSE Nil
            IN [state |-> next_st, epoch |-> res_epoch, leader |-> next_ld,
                voted_for |-> Nil, votes_granted |-> {}, vote_asked |-> {},
                has_fetched |-> FALSE, handled |-> TRUE, lost_lead |-> (state[s] = "Leader"),
                transitioned |-> TRUE]
      [] res_err \in {"FencedLeaderEpoch", "NotLeader"} ->
            \* Same epoch error: discover leader if we didn't know one (and it isn't us)
            IF res_leader # Nil /\ leader[s] = Nil /\ res_leader # s
            THEN [state |-> "Follower", epoch |-> epoch[s], leader |-> res_leader,
                  voted_for |-> voted_for[s], votes_granted |-> {}, vote_asked |-> {},
                  has_fetched |-> FALSE, handled |-> TRUE, lost_lead |-> (state[s] = "Leader"),
                  transitioned |-> TRUE]
            ELSE [state |-> state[s], epoch |-> epoch[s], leader |-> leader[s],
                  voted_for |-> voted_for[s], votes_granted |-> votes_granted[s],
                  vote_asked |-> vote_asked[s], has_fetched |-> has_fetched[s],
                  handled |-> TRUE, lost_lead |-> FALSE, transitioned |-> FALSE]
      [] res_leader # Nil /\ leader[s] = Nil /\ res_leader # s ->
            [state |-> "Follower", epoch |-> epoch[s], leader |-> res_leader,
             voted_for |-> voted_for[s], votes_granted |-> {}, vote_asked |-> {},
             has_fetched |-> FALSE, handled |-> (res_err # Nil), lost_lead |-> (state[s] = "Leader"),
             transitioned |-> TRUE]
      [] OTHER ->
            [state |-> state[s], epoch |-> epoch[s], leader |-> leader[s],
             voted_for |-> voted_for[s], votes_granted |-> votes_granted[s],
             vote_asked |-> vote_asked[s], has_fetched |-> has_fetched[s],
             handled |-> FALSE, lost_lead |-> FALSE, transitioned |-> FALSE]

\* NOT PART OF THE PROTOCOL (checkQuorum timer abstraction):
\* Peeks at global AliveServers, can_reach, and peer epochs instead of tracking
\* per-peer fetch timestamps. Early/spurious resignations are covered by SpuriousLeaderResign.
LeaderHasQuorumUnder(s, reach) ==
    LET members == MembersOf(s)
        healthy_peers == { p \in members :
                             /\ p \in AliveServers
                             /\ (p = s \/ (p \in reach[s] /\ s \in reach[p]))
                             /\ epoch[p] <= epoch[s] }
    IN IsQuorum(healthy_peers, members)

LeaderLacksQuorum(s) == ~LeaderHasQuorumUnder(s, can_reach)

\* NOT PART OF THE PROTOCOL (stones-vs-ripples liveness/finiteness guard):
\* Peeks globally to split non-competing (Ripple) vs competing (DisruptiveBecomeCandidate
\* Stone) Prospective -> Candidate promotions.
BqeComingFromLeader(s) ==
    \E ldr \in AliveServers :
        /\ state[ldr] = "Leader"
        /\ s \in MembersOf(ldr)
        /\ Connected(s, ldr)
        /\ ~LeaderLacksQuorum(ldr)
        /\ (epoch[ldr] > epoch[s] \/ (epoch[ldr] = epoch[s] /\ leader[s] = Nil))

\* Network partition reachability helpers
DropServerLinksReach(s, T) ==
    IF SymmetricLinks
    THEN [p \in Server |->
             IF p = s THEN can_reach[p] \ T
             ELSE IF p \in T THEN can_reach[p] \ {s}
             ELSE can_reach[p]]
    ELSE [can_reach EXCEPT ![s] = @ \ T]

\* Constant superset of multi-server cuts (|S| >= 2; |S| = 1 is covered by DropServerLinks).
ClusterCuts ==
    { S \in SUBSET Server :
        /\ Cardinality(S) >= 2
        /\ IF SymmetricLinks
           THEN Cardinality(S) * 2 <= Cardinality(Server)
           ELSE S # Server }

PartitionClusterReach(S, other) ==
    IF SymmetricLinks
    THEN [p \in Server |->
             IF p \in S THEN can_reach[p] \ other
             ELSE IF p \in other THEN can_reach[p] \ S
             ELSE can_reach[p]]
    ELSE [p \in Server |->
             IF p \in S THEN can_reach[p] \ other
             ELSE can_reach[p]]

\* NOT PART OF THE PROTOCOL (fault-model viability constraint):
\* Enforces Raft's f < N/2 assumption so a permanent crash never leaves an active
\* configuration without a connected live majority or an electable voter under current links.
CrashPreservesViability(s) ==
    LET rem_alive == AliveServers \ {s}
        rem_reach == [p \in Server |-> IF p = s THEN {} ELSE can_reach[p] \ {s}]
    IN /\ \A v \in rem_alive :
            MembersOf(v) # {} => ConfigHasConnectedQuorum(MembersOf(v), rem_reach, rem_alive)
       /\ ClusterCanElect(rem_reach, rem_alive)

\* NOT PART OF THE PROTOCOL (timer abstractions & state-space / liveness guards)
\*
\* The helpers below peek at global state/topology to replace real-time clocks,
\* encode RTT << electionTimeout, avoid competing-election livelock in fair Ripples
\* (covered instead by the budgeted SpuriousTimeout Stone), and prune no-op Fetches.

\* NOT PART OF THE PROTOCOL (fetch timer abstraction):
LeaderUnreachable(s) ==
    \A ldr \in Server :
        ldr = leader[s] =>
            ~(ldr \in AliveServers /\ Connected(s, ldr) /\ state[ldr] = "Leader" /\ epoch[ldr] = epoch[s])

\* NOT PART OF THE PROTOCOL (stones-vs-ripples real-time assumption: fetch RTT << electionTimeout):
\* True when a viable leader at >= ep is still onboarding its connected quorum
\* (delivering BeginQuorumEpoch and receiving each quorum follower's first Fetch).
\* Racing an election timeout ahead of initial leader onboarding is a timing stone (SpuriousTimeout).
LeaderOnboardingAtOrAbove(ep) ==
    \E ldr \in AliveServers :
        /\ state[ldr] = "Leader"
        /\ epoch[ldr] >= ep
        /\ LET members == MembersOf(ldr)
           IN /\ ldr \in members
              /\ ~LeaderLacksQuorum(ldr)
              /\ LET ready == { m \in members :
                                   /\ m \in AliveServers
                                   /\ (m = ldr \/ Connected(ldr, m))
                                   /\ epoch[m] = epoch[ldr]
                                   /\ leader[m] = ldr
                                   /\ (m = ldr \/ has_fetched[m]) }
                 IN ~IsQuorum(ready, members)

\* NOT PART OF THE PROTOCOL (stones-vs-ripples liveness/finiteness guard):
\* True when another server is already running an election (Prospective or Candidate) at >= ep.
\* Simultaneous competing timeouts (timer collisions) are modeled as SpuriousTimeout (a Stone).
ElectionInProgressAtOrAbove(ep) ==
    \E p \in AliveServers :
        state[p] \in {"Prospective", "Candidate"} /\ epoch[p] >= ep

\* NOT PART OF THE PROTOCOL (election timer abstraction):
HasReachableHealthyLeader(s) ==
    \E ldr \in AliveServers :
        /\ state[ldr] = "Leader"
        /\ s \in MembersOf(ldr)
        /\ epoch[ldr] >= epoch[s]
        /\ Connected(s, ldr)
        /\ ~LeaderLacksQuorum(ldr)

\* NOT PART OF THE PROTOCOL (state-space / no-op pruning):
PeerHasNewLeaderOrEpoch(s, peer) ==
    \/ epoch[peer] > epoch[s]
    \/ (epoch[peer] = epoch[s] /\ leader[peer] # Nil /\ leader[peer] # s /\ leader[s] = Nil)

\* NOT PART OF THE PROTOCOL (state-space / no-op pruning):
\* Suppresses periodic heartbeat/probe Fetches that would leave all state unchanged.
FetchNeeded(s, peer) ==
    \/ PeerHasNewLeaderOrEpoch(s, peer)
    \/ /\ state[s] = "Follower"
       /\ peer = leader[s]
       /\ state[peer] = "Leader"
       /\ epoch[peer] = epoch[s]
       /\ \/ ~has_fetched[s]
          \/ log[s] # log[peer]
          \/ (hwm[peer] > 0 /\ hwm[s] # hwm[peer])
          \/ match_index[peer][s] < Len(log[s])

\* ******************************************************************
\* ACTIONS
\* ******************************************************************

(* ---------------------------------------------------------
    Sub-actions (shared state updates called by actions)

    * ResetConnections: clears in-flight Fetch and Vote response
      slots on state transitions or restart (KRaft's
      resetConnections / RequestManager.resetAll).
    * FailPendingAcks: negatively acknowledges all uncommitted
      client writes held by a server stepping down or crashing.
    * ApplyQuorumOutcome: applies the quorum-field record
      returned by CommonResponseOutcome to server s.
    * ApplyLinkDrop: enforces quorum viability on `new_reach`,
      drops in-flight RPC responses and BeginQuorumEpoch buffers
      whose delivery link went down, and charges one stone.
-----------------------------------------------------------*)

ResetConnections(s) ==
    /\ fetch_res' = [fetch_res EXCEPT ![s] = NoFetchRes]
    /\ vote_res'  = [vote_res  EXCEPT ![s] = EmptyVoteRow]

FailPendingAcks(s) ==
    /\ pending_ack' = [pending_ack EXCEPT ![s] = {}]
    /\ val_status'  = [v \in Value |-> IF v \in pending_ack[s] THEN "NegAcked" ELSE val_status[v]]

ApplyQuorumOutcome(s, out) ==
    /\ state'         = [state         EXCEPT ![s] = out.state]
    /\ epoch'         = [epoch         EXCEPT ![s] = out.epoch]
    /\ leader'        = [leader        EXCEPT ![s] = out.leader]
    /\ voted_for'     = [voted_for     EXCEPT ![s] = out.voted_for]
    /\ votes_granted' = [votes_granted EXCEPT ![s] = out.votes_granted]
    /\ vote_asked'    = [vote_asked    EXCEPT ![s] = out.vote_asked]
    /\ has_fetched'   = [has_fetched   EXCEPT ![s] = out.has_fetched]

ApplyLinkDrop(new_reach) ==
    \* NOT PART OF THE PROTOCOL (fault-model viability constraint):
    \* Because HealLink has no fairness, keep an electable voter overall and (when
    \* reconfiguration is enabled) a connected majority for every active configuration.
    /\ ClusterCanElect(new_reach, AliveServers)
    /\ ReconfigEnabled => \A v \in AliveServers :
           MembersOf(v) # {} => ConfigHasConnectedQuorum(MembersOf(v), new_reach, AliveServers)
    /\ can_reach' = new_reach
    /\ fetch_res' = [s \in Server |->
                        IF fetch_res[s].result # "None" /\ s \notin new_reach[fetch_res[s].source]
                        THEN NoFetchRes ELSE fetch_res[s]]
    /\ vote_res'  = [s \in Server |-> [p \in Server |->
                        IF vote_res[s][p].active /\ s \notin new_reach[p]
                        THEN NoVoteRes ELSE vote_res[s][p]]]
    /\ bqe_buf'   = [l \in Server |-> [p \in Server |->
                        IF bqe_buf[l][p] # Nil /\ p \notin new_reach[l]
                        THEN Nil ELSE bqe_buf[l][p]]]
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<quorumVars, logVars, leaderVars, val_status, reconfig_ctrs>>

\* Stones (Perturbations & Workload — Budgeted, NO Fairness) ----------

(* ---------------------------------------------------------
    ACTION: DropServerLinks

    Drops any nonempty subset T of server s's currently active
    outgoing links for 1 perturbation stone (both directions when
    SymmetricLinks = TRUE, or directed s -> T when FALSE).

    Subsumes single-link drops (|T| = 1, e.g. L -- F2 -- F1),
    partial leader quorum loss (e.g. L -- F1 -- {F2, F3} on 4
    nodes), and full server isolation (T = can_reach[s], or a
    full outbound blackhole when asymmetric). Always preserves an
    electable majority via ClusterCanElect.
-----------------------------------------------------------*)

DropServerLinks(s, T) ==
    /\ perturb_ctr < MaxPerturbations
    /\ s \in AliveServers
    /\ T # {}
    /\ T \subseteq can_reach[s]
    /\ ApplyLinkDrop(DropServerLinksReach(s, T))

(* ---------------------------------------------------------
    ACTION: PartitionCluster

    Cuts all links across a multi-server partition S | (Alive \ S)
    for 1 perturbation stone (|S| >= 2; single-node cuts are
    covered by DropServerLinks). Requires at least one active link
    crossing the cut so no stone is wasted on a no-op.

    Covers survivable rack/AZ splits (such as 2-vs-3 on 5 nodes,
    or 2-vs-2 with an observer/dead voter) under SymmetricLinks,
    and one-way multi-server cuts plus full inbound isolation
    (all peers -x-> target) when SymmetricLinks = FALSE.
-----------------------------------------------------------*)

PartitionCluster(S) ==
    /\ perturb_ctr < MaxPerturbations
    /\ S \subseteq AliveServers
    \* NOT PART OF THE PROTOCOL: fault-injector symmetry breaking & no-op cut pruning
    /\ IF SymmetricLinks
       THEN Cardinality(S) * 2 <= Cardinality(AliveServers)
       ELSE S # AliveServers
    /\ LET other == AliveServers \ S
       IN /\ \E a \in S : can_reach[a] \intersect other # {}
          /\ ApplyLinkDrop(PartitionClusterReach(S, other))

(* ---------------------------------------------------------
    ACTION: HealLink

    Restores a previously dropped link (a, b) (both directions
    when SymmetricLinks = TRUE, or directed a -> b when FALSE).

    Unbudgeted so partitions can heal incrementally in any order,
    and intentionally given NO fairness so survivable partial
    partitions may persist forever during liveness checking.
-----------------------------------------------------------*)

HealLink(a, b) ==
    /\ a \in AliveServers /\ b \in AliveServers /\ a # b
    /\ b \notin can_reach[a]
    /\ can_reach' = IF SymmetricLinks
                    THEN [can_reach EXCEPT ![a] = @ \union {b}, ![b] = @ \union {a}]
                    ELSE [can_reach EXCEPT ![a] = @ \union {b}]
    /\ UNCHANGED <<quorumVars, logVars, leaderVars, fetch_res, vote_res, bqe_buf,
                   val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: RestartWithState

    Server s restarts while preserving its durable state (epoch,
    leader, voted_for, log) and losing all volatile state (hwm,
    has_fetched, votes_granted, vote_asked, match_index,
    pending_ack, in-flight RPC responses).

    Mirrors KRaft's QuorumState.initialize:
      * leader = s                  -> Resigned (clears voted_for)
      * voted_for = s               -> Candidate (retains self-vote)
      * known leader in MembersOf   -> Follower
      * otherwise                   -> Unattached
-----------------------------------------------------------*)

RestartWithState(s) ==
    /\ perturb_ctr < MaxPerturbations
    /\ s \in AliveServers
    /\ LET next_st == CASE leader[s] = s                                -> "Resigned"
                        [] voted_for[s] = s                             -> "Candidate"
                        [] leader[s] # Nil /\ leader[s] \in MembersOf(s) -> "Follower"
                        [] OTHER                                        -> "Unattached"
           next_ld == CASE next_st = "Resigned" -> s
                        [] next_st = "Follower" -> leader[s]
                        [] OTHER                -> Nil
           next_vf == IF next_st = "Resigned" THEN Nil ELSE voted_for[s]
           self_v  == IF next_st = "Candidate" THEN {s} ELSE {}
       IN /\ state'         = [state         EXCEPT ![s] = next_st]
          /\ leader'        = [leader        EXCEPT ![s] = next_ld]
          /\ voted_for'     = [voted_for     EXCEPT ![s] = next_vf]
          /\ votes_granted' = [votes_granted EXCEPT ![s] = self_v]
          /\ vote_asked'    = [vote_asked    EXCEPT ![s] = self_v]
          /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
          /\ hwm'           = [hwm           EXCEPT ![s] = 0]
          /\ match_index'   = [match_index   EXCEPT ![s] = ZeroMatchMap]
          /\ FailPendingAcks(s)
          /\ ResetConnections(s)
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<epoch, log, voters, can_reach, bqe_buf, reconfig_ctrs>>

(* ---------------------------------------------------------
    ACTION: CrashLoseState

    Voter s permanently crashes and loses all durable and volatile
    state, transitioning to "Dead" and dropping all links and
    in-flight RPCs/BQEs to or from s.

    Guarded by CrashPreservesViability so every surviving active
    configuration retains a live majority and an electable voter
    under current connectivity.
-----------------------------------------------------------*)

CrashLoseState(s) ==
    /\ perturb_ctr < MaxPerturbations
    /\ IsVoter(s)
    /\ CrashPreservesViability(s) \* NOT PART OF THE PROTOCOL: fault-model f < N/2 viability constraint
    /\ state'         = [state         EXCEPT ![s] = "Dead"]
    /\ epoch'         = [epoch         EXCEPT ![s] = 0]
    /\ leader'        = [leader        EXCEPT ![s] = Nil]
    /\ voted_for'     = [voted_for     EXCEPT ![s] = Nil]
    /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
    /\ votes_granted' = [votes_granted EXCEPT ![s] = {}]
    /\ vote_asked'    = [vote_asked    EXCEPT ![s] = {}]
    /\ log'           = [log           EXCEPT ![s] = <<>>]
    /\ hwm'           = [hwm           EXCEPT ![s] = 0]
    /\ voters'        = [voters        EXCEPT ![s] = {}]
    /\ match_index'   = [match_index   EXCEPT ![s] = ZeroMatchMap]
    /\ FailPendingAcks(s)
    /\ can_reach'     = [p \in Server |-> IF p = s THEN {} ELSE can_reach[p] \ {s}]
    /\ fetch_res'     = [p \in Server |->
                            IF p = s \/ (fetch_res[p].result # "None" /\ fetch_res[p].source = s)
                            THEN NoFetchRes ELSE fetch_res[p]]
    /\ vote_res'      = [p \in Server |-> [q \in Server |->
                            IF p = s \/ q = s THEN NoVoteRes ELSE vote_res[p][q]]]
    /\ bqe_buf'       = [p \in Server |-> [q \in Server |->
                            IF p = s \/ q = s THEN Nil ELSE bqe_buf[p][q]]]
    /\ perturb_ctr'   = perturb_ctr + 1
    /\ UNCHANGED reconfig_ctrs

(* ---------------------------------------------------------
    ACTION: SpuriousTimeout

    Models an unprovoked timer expiry (such as a GC pause, clock
    jitter, or simultaneous competing election timeout) on a live
    voter in Follower, Unattached, or Candidate state.

    Transitions s to Prospective without incrementing epoch,
    resets its leader lease and in-flight connections, and charges
    1 perturbation stone so timer collisions remain finite.
-----------------------------------------------------------*)

SpuriousTimeout(s) ==
    /\ perturb_ctr < MaxPerturbations
    /\ IsVoter(s)
    /\ state[s] \in {"Follower", "Unattached", "Candidate"}
    /\ state'         = [state         EXCEPT ![s] = "Prospective"]
    /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
    /\ votes_granted' = [votes_granted EXCEPT ![s] = {s}]
    /\ vote_asked'    = [vote_asked    EXCEPT ![s] = {s}]
    /\ ResetConnections(s)
    /\ perturb_ctr'   = perturb_ctr + 1
    /\ UNCHANGED <<epoch, leader, voted_for, logVars, leaderVars, can_reach, bqe_buf,
                   val_status, reconfig_ctrs>>

(* ---------------------------------------------------------
    ACTION: SpuriousLeaderResign

    Models a leader resigning voluntarily or due to a transient
    timing pause even while still holding a connected majority.

    Transitions s from Leader to Resigned, clears volatile leader
    state (hwm, match_index), NegAcks pending writes, resets
    connections, and charges 1 perturbation stone.
-----------------------------------------------------------*)

SpuriousLeaderResign(s) ==
    /\ perturb_ctr < MaxPerturbations
    /\ state[s] = "Leader"
    /\ state'       = [state       EXCEPT ![s] = "Resigned"]
    /\ voted_for'   = [voted_for   EXCEPT ![s] = Nil]
    /\ hwm'         = [hwm         EXCEPT ![s] = 0]
    /\ match_index' = [match_index EXCEPT ![s] = ZeroMatchMap]
    /\ FailPendingAcks(s)
    /\ ResetConnections(s)
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<epoch, leader, has_fetched, votes_granted, vote_asked,
                   log, voters, can_reach, bqe_buf, reconfig_ctrs>>

(* ---------------------------------------------------------
    ACTION: DisruptiveBecomeCandidate

    Models the timing race where a Prospective voter that has won
    a pre-vote quorum advances to Candidate (bumping epoch + 1)
    concurrently with another active Candidate or while a viable
    Leader's BeginQuorumEpoch is in flight to it.

    Budgeted as a stone so competing-election races are explored
    exhaustively without creating infinite livelock cycles.
-----------------------------------------------------------*)

DisruptiveBecomeCandidate(s) ==
    /\ perturb_ctr < MaxPerturbations
    /\ state[s] = "Prospective"
    /\ LET members == MembersOf(s)
       IN /\ s \in members
          /\ IsQuorum(votes_granted[s], members)
    \* NOT PART OF THE PROTOCOL: stones-vs-ripples split with HandleVoteResponse / ConcludePreVote
    /\ \/ (\E p \in AliveServers : state[p] = "Candidate")
       \/ BqeComingFromLeader(s)
    /\ state'         = [state         EXCEPT ![s] = "Candidate"]
    /\ epoch'         = [epoch         EXCEPT ![s] = epoch[s] + 1]
    /\ leader'        = [leader        EXCEPT ![s] = Nil]
    /\ voted_for'     = [voted_for     EXCEPT ![s] = s]
    /\ votes_granted' = [votes_granted EXCEPT ![s] = {s}]
    /\ vote_asked'    = [vote_asked    EXCEPT ![s] = {s}]
    /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
    /\ ResetConnections(s)
    /\ perturb_ctr'   = perturb_ctr + 1
    /\ UNCHANGED <<logVars, leaderVars, can_reach, bqe_buf, val_status, reconfig_ctrs>>

(* ---------------------------------------------------------
    ACTION: ClientWrite

    A client submits an unsent value v to Leader s, which appends
    an Append entry at epoch[s] to its local log. On a 1-node
    cluster the entry commits and PosAcks immediately; otherwise
    v enters pending_ack[s] with status "Pending" until committed
    by voter fetches or NegAcked on leader step-down/crash.
-----------------------------------------------------------*)

ClientWrite(s, v) ==
    /\ state[s] = "Leader"
    /\ val_status[v] = "NotSent"
    /\ LET entry   == MkAppend(epoch[s], v)
           new_log == Append(log[s], entry)
           solo    == MembersOf(s) = {s}
       IN /\ log'         = [log EXCEPT ![s] = new_log]
          /\ hwm'         = IF solo THEN [hwm EXCEPT ![s] = Len(new_log)] ELSE hwm
          /\ pending_ack' = IF solo THEN pending_ack ELSE [pending_ack EXCEPT ![s] = @ \union {v}]
          /\ val_status'  = [val_status EXCEPT ![v] = IF solo THEN "PosAcked" ELSE "Pending"]
    /\ UNCHANGED <<quorumVars, voters, match_index, netVars, budgetVars>>

(* ---------------------------------------------------------
    ACTION: StartNewServer

    Brings a NotStarted server s online as an Unattached observer
    (only enabled when AddVoter reconfiguration is enabled) with
    bidirectional connectivity to all currently alive servers.
-----------------------------------------------------------*)

StartNewServer(s) ==
    /\ MaxAddReconfigs > 0
    /\ state[s] = "NotStarted"
    /\ state'     = [state     EXCEPT ![s] = "Unattached"]
    /\ can_reach' = [p \in Server |->
                        IF p = s THEN AliveServers
                        ELSE IF p \in AliveServers THEN can_reach[p] \union {s}
                        ELSE can_reach[p]]
    /\ UNCHANGED <<epoch, leader, voted_for, has_fetched, votes_granted, vote_asked,
                   logVars, leaderVars, fetch_res, vote_res, bqe_buf, val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: AddVoter

    KIP-853 reconfiguration: Leader s appends a VotersCommand
    adding a caught-up live observer `target` to the voter set.

    Protocol guards: all prior config entries committed, a commit
    in the current epoch, and `match_index[s][target] = Len(log[s])`
    (KRaft's AddVoterHandler / isReplicaCaughtUp).

    Non-protocol operator guards: requires `target \in AliveServers`
    and a connected majority of `new_members` so an admin command
    cannot permanently brick the cluster under unfair HealLink.
-----------------------------------------------------------*)

AddVoter(s, target) ==
    /\ reconfig_ctrs.add < MaxAddReconfigs
    /\ state[s] = "Leader"
    /\ target \in AliveServers \* NOT PART OF THE PROTOCOL: operator assumes target has not just died
    /\ ConfigCommitted(s)
    /\ LeaderHasCommittedInCurrentEpoch(s)
    \* KRaft AddVoterHandler checks LeaderState.isReplicaCaughtUp before appending VotersRecord.
    /\ match_index[s][target] = Len(log[s])
    /\ LET cur_members == MembersOf(s)
       IN /\ target \notin cur_members
          /\ Cardinality(cur_members) < MaxClusterSize
          /\ LET new_members == cur_members \union {target}
                 \* NOT PART OF THE PROTOCOL (operator viability constraint):
                 \* Because HealLink has no fairness, prevent an admin add from wedging the cluster.
                 reachable_voters == { p \in new_members :
                                          p \in AliveServers /\ (p = s \/ Connected(s, p)) }
             IN /\ IsQuorum(reachable_voters, new_members)
                /\ LET entry == MkVotersCommand(epoch[s], reconfig_ctrs.next_id, new_members)
                   IN /\ log' = [log EXCEPT ![s] = Append(log[s], entry)]
                      /\ voters' = [voters EXCEPT ![s] = new_members]
                      /\ reconfig_ctrs' = [reconfig_ctrs EXCEPT !.add = @ + 1, !.next_id = @ + 1]
    /\ UNCHANGED <<quorumVars, hwm, leaderVars, netVars,
                   val_status, perturb_ctr>>

(* ---------------------------------------------------------
    ACTION: RemoveVoter

    KIP-853 reconfiguration: Leader s appends a VotersCommand
    removing voter `target` (which may be s itself).

    Protocol guards: all prior config entries committed and a
    commit in the current epoch.

    Non-protocol operator guard: requires `new_members` to retain
    an electable connected majority (`electable`, even after leader
    self-removal) so an admin removal cannot permanently brick the
    cluster under unfair HealLink. Does NOT require s itself to
    reach a quorum of `new_members`, allowing partitioned leaders
    to append uncommitted removals that later leaders roll back.
-----------------------------------------------------------*)

RemoveVoter(s, target) ==
    /\ reconfig_ctrs.remove < MaxRemoveReconfigs
    /\ state[s] = "Leader"
    /\ ConfigCommitted(s)
    /\ LeaderHasCommittedInCurrentEpoch(s)
    /\ LET cur_members == MembersOf(s)
       IN /\ target \in cur_members
          /\ Cardinality(cur_members) > MinClusterSize
          /\ LET new_members == cur_members \ {target}
                 \* NOT PART OF THE PROTOCOL (operator viability constraint):
                 \* Because HealLink has no fairness, new_members must retain an electable
                 \* connected majority (even after s resigns on self-removal) so an admin
                 \* removal cannot permanently brick the cluster.
                 electable == ConfigHasConnectedQuorum(new_members, can_reach, AliveServers)
             IN /\ electable
                /\ LET entry == MkVotersCommand(epoch[s], reconfig_ctrs.next_id, new_members)
                   IN /\ log' = [log EXCEPT ![s] = Append(log[s], entry)]
                      /\ voters' = [voters EXCEPT ![s] = new_members]
                      /\ reconfig_ctrs' = [reconfig_ctrs EXCEPT !.remove = @ + 1, !.next_id = @ + 1]
    /\ UNCHANGED <<quorumVars, hwm, leaderVars, netVars,
                   val_status, perturb_ctr>>

\* Ripples (Protocol Recovery & Progress — Unbudgeted, WITH Fairness) -

(* ---------------------------------------------------------
    ACTION: CheckQuorumResign

    Leader s detects that it can no longer sustain bidirectional
    contact with a majority of non-stale voters (LeaderLacksQuorum)
    and resigns.

    Critical for preventing the Pre-Vote leader-lease deadlock
    (e.g. L -- F1 -- {F2, F3} on 4 nodes): once s resigns, F1 stops
    refreshing has_fetched and can grant Pre-Votes to {F2, F3}.
-----------------------------------------------------------*)

CheckQuorumResign(s) ==
    /\ state[s] = "Leader"
    /\ LeaderLacksQuorum(s) \* NOT PART OF THE PROTOCOL: checkQuorum timer abstraction (early resigns via SpuriousLeaderResign)
    /\ state'       = [state       EXCEPT ![s] = "Resigned"]
    /\ voted_for'   = [voted_for   EXCEPT ![s] = Nil]
    /\ hwm'         = [hwm         EXCEPT ![s] = 0]
    /\ match_index' = [match_index EXCEPT ![s] = ZeroMatchMap]
    /\ FailPendingAcks(s)
    /\ ResetConnections(s)
    /\ UNCHANGED <<epoch, leader, has_fetched, votes_granted, vote_asked,
                   log, voters, can_reach, bqe_buf, budgetVars>>

(* ---------------------------------------------------------
    ACTION: FollowerFetchTimeout

    A voting Follower s whose known leader is unreachable
    (LeaderUnreachable) transitions to Prospective at its current
    epoch (without bumping epoch) to run KIP-996 Pre-Vote.

    Observers never become Prospective (they transition to
    Unattached via ObserverFetchTimeout). Non-protocol guards
    prevent racing initial leader onboarding or an already-active
    election at >= epoch[s] (those timing collisions are modeled
    by the budgeted SpuriousTimeout Stone).
-----------------------------------------------------------*)

FollowerFetchTimeout(s) ==
    /\ state[s] = "Follower"
    /\ s \in MembersOf(s)
    \* NOT PART OF THE PROTOCOL: fetch timer abstraction & stones-vs-ripples finiteness guards
    /\ LeaderUnreachable(s)
    /\ ~LeaderOnboardingAtOrAbove(epoch[s])
    /\ ~ElectionInProgressAtOrAbove(epoch[s])
    /\ state'         = [state         EXCEPT ![s] = "Prospective"]
    /\ votes_granted' = [votes_granted EXCEPT ![s] = {s}]
    /\ vote_asked'    = [vote_asked    EXCEPT ![s] = {s}]
    /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
    /\ ResetConnections(s)
    /\ UNCHANGED <<epoch, leader, voted_for, logVars, leaderVars, can_reach, bqe_buf, val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: ObserverFetchTimeout

    An observer Follower s whose known leader is unreachable
    (LeaderUnreachable) times out and transitions to Unattached
    at its current epoch (KRaft's pollFollowerAsObserver ->
    transitionToUnattached) so it can probe peers via CallFetch.
-----------------------------------------------------------*)

ObserverFetchTimeout(s) ==
    /\ IsObserver(s)
    /\ state[s] = "Follower"
    /\ LeaderUnreachable(s) \* NOT PART OF THE PROTOCOL: fetch timer abstraction
    /\ state'       = [state       EXCEPT ![s] = "Unattached"]
    /\ leader'      = [leader      EXCEPT ![s] = Nil]
    /\ has_fetched' = [has_fetched EXCEPT ![s] = FALSE]
    /\ ResetConnections(s)
    /\ UNCHANGED <<epoch, voted_for, votes_granted, vote_asked, logVars, leaderVars,
                   can_reach, bqe_buf, val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: ElectionTimeout

    Causal election timeout transitioning a voter s to Prospective
    at its current epoch:
      * Unattached voter with no reachable healthy leader (and no
        onboarding leader or active election at >= epoch[s]).
      * Candidate voter that has not won a quorum and can no longer
        reach one (PotentialVotes below quorum).
-----------------------------------------------------------*)

ElectionTimeout(s) ==
    /\ state[s] \in {"Unattached", "Candidate"}
    /\ LET members == MembersOf(s)
       IN /\ s \in members
          /\ \/ /\ state[s] = "Unattached"
                \* NOT PART OF THE PROTOCOL: timer abstraction & stones-vs-ripples finiteness guards
                /\ ~HasReachableHealthyLeader(s)
                /\ ~LeaderOnboardingAtOrAbove(epoch[s])
                /\ ~ElectionInProgressAtOrAbove(epoch[s])
             \/ /\ state[s] = "Candidate"
                /\ ~IsQuorum(votes_granted[s], members)
                /\ ~IsQuorum(PotentialVotes(s, members), members) \* NOT PART OF THE PROTOCOL: RPC/election timeout abstraction
    /\ state'         = [state         EXCEPT ![s] = "Prospective"]
    /\ votes_granted' = [votes_granted EXCEPT ![s] = {s}]
    /\ vote_asked'    = [vote_asked    EXCEPT ![s] = {s}]
    /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
    /\ ResetConnections(s)
    /\ UNCHANGED <<epoch, leader, voted_for, logVars, leaderVars, can_reach, bqe_buf, val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: ResignedTimeout

    A Resigned server s finishes its election timeout, increments
    its durable epoch by 1, clears leader/voted_for, and
    transitions to Unattached.
-----------------------------------------------------------*)

ResignedTimeout(s) ==
    /\ state[s] = "Resigned"
    /\ state'         = [state         EXCEPT ![s] = "Unattached"]
    /\ epoch'         = [epoch         EXCEPT ![s] = epoch[s] + 1]
    /\ leader'        = [leader        EXCEPT ![s] = Nil]
    /\ voted_for'     = [voted_for     EXCEPT ![s] = Nil]
    /\ votes_granted' = [votes_granted EXCEPT ![s] = {}]
    /\ vote_asked'    = [vote_asked    EXCEPT ![s] = {}]
    /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
    /\ ResetConnections(s)
    /\ UNCHANGED <<logVars, leaderVars, can_reach, bqe_buf, val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: CallVote

    Step 1 of the 2-step Vote / PreVote RPC: Prospective or
    Candidate voter s sends a VoteRequest (pre_vote = TRUE when
    Prospective, FALSE when Candidate) to peer and peer immediately
    processes it, placing the response in vote_res[s][peer] if the
    return link peer -> s is up (modeling half-failed RPCs when
    asymmetric).

    On Pre-Vote, peer grants only if log_ok holds and peer is not
    a Leader or a Follower with an active lease (has_fetched = TRUE).
    On Standard Vote, peer bumps to a higher epoch (stepping down
    if Leader), enforces single-vote-per-epoch, and resets a
    Prospective peer's EpochElection on grant (prospectiveAddVotedState).
-----------------------------------------------------------*)

CallVote(s, peer) ==
    /\ state[s] \in {"Prospective", "Candidate"}
    /\ ~vote_res[s][peer].active
    \* NOT PART OF THE PROTOCOL (2-step RPC abstraction): skips undeliverable calls;
    \* request send and peer processing are atomic (omits stale in-flight requests).
    /\ peer \in AliveServers
    /\ CanReach(s, peer)
    /\ LET members == MembersOf(s)
       IN /\ s \in members
          /\ peer \in members \ vote_asked[s]
          /\ ~IsQuorum(votes_granted[s], members)
    /\ LET pre_vote == (state[s] = "Prospective")
           req_ep   == epoch[s]
           req_off  == Len(log[s])
           req_lep  == LastEpoch(log[s])
           err      == CASE (IF pre_vote THEN req_lep > req_ep ELSE req_lep >= req_ep) -> "InvalidRequest"
                         [] req_ep < epoch[peer] -> "FencedLeaderEpoch"
                         [] OTHER                -> Nil
       IN LET bumped      == err = Nil /\ req_ep > epoch[peer]
              p_st0       == IF bumped THEN "Unattached" ELSE state[peer]
              p_ep0       == IF err = Nil THEN req_ep ELSE epoch[peer]
              p_ld0       == IF bumped THEN Nil          ELSE leader[peer]
              p_vf0       == IF bumped THEN Nil          ELSE voted_for[peer]
              p_hf0       == IF bumped THEN FALSE        ELSE has_fetched[peer]
              log_ok      == CompareLog(req_off, req_lep, Len(log[peer]), LastEpoch(log[peer])) >= 0
              grant       == /\ err = Nil
                             /\ IF pre_vote
                                THEN /\ log_ok
                                     /\ \/ p_st0 \in {"Unattached", "Prospective", "Candidate", "Resigned"}
                                        \/ (p_st0 = "Follower" /\ ~p_hf0)
                                ELSE /\ p_st0 \in {"Unattached", "Prospective"}
                                     /\ CASE p_vf0 # Nil -> p_vf0 = s
                                          [] p_ld0 # Nil -> FALSE
                                          [] OTHER       -> log_ok
              p_vf1       == IF err = Nil /\ ~pre_vote /\ grant THEN s ELSE p_vf0
              \* KRaft prospectiveAddVotedState resets Prospective's EpochElection on granting a standard vote.
              voted_prosp == err = Nil /\ ~bumped /\ ~pre_vote /\ grant /\ p_st0 = "Prospective" /\ p_vf0 = Nil
              lost_lead   == err = Nil /\ state[peer] = "Leader" /\ p_st0 # "Leader"
              res         == [active |-> TRUE, epoch |-> p_ep0, leader |-> p_ld0,
                              granted |-> grant, pre_vote |-> pre_vote, error |-> err]
          IN /\ state'         = [state         EXCEPT ![peer] = p_st0]
             /\ epoch'         = [epoch         EXCEPT ![peer] = p_ep0]
             /\ leader'        = [leader        EXCEPT ![peer] = p_ld0]
             /\ voted_for'     = [voted_for     EXCEPT ![peer] = p_vf1]
             /\ has_fetched'   = [has_fetched   EXCEPT ![peer] = p_hf0]
             /\ votes_granted' = [votes_granted EXCEPT ![peer] = IF bumped THEN {} ELSE IF voted_prosp THEN {peer} ELSE @]
             /\ vote_asked'    = [vote_asked    EXCEPT ![s] = @ \union {peer},
                                                       ![peer] = IF bumped THEN {} ELSE IF voted_prosp THEN {peer} ELSE @]
             /\ fetch_res'     = IF bumped THEN [fetch_res EXCEPT ![peer] = NoFetchRes] ELSE fetch_res
             /\ vote_res'      = [vote_res      EXCEPT ![s][peer] =
                                     IF CanReach(peer, s) THEN res ELSE NoVoteRes,
                                                       ![peer] = IF bumped THEN EmptyVoteRow ELSE @]
             /\ match_index'   = IF lost_lead THEN [match_index EXCEPT ![peer] = ZeroMatchMap] ELSE match_index
             /\ pending_ack'   = IF lost_lead THEN [pending_ack EXCEPT ![peer] = {}] ELSE pending_ack
             /\ val_status'    = IF lost_lead
                                 THEN [v \in Value |-> IF v \in pending_ack[peer] THEN "NegAcked" ELSE val_status[v]]
                                 ELSE val_status
             /\ UNCHANGED <<logVars, can_reach, bqe_buf, budgetVars>>

(* ---------------------------------------------------------
    ACTION: HandleVoteResponse

    Step 2 of the 2-step Vote / PreVote RPC: server s consumes the
    buffered response in vote_res[s][peer] (unconditionally clearing
    the slot). Runs CommonResponseOutcome first to discover higher
    epochs or leaders, then records a granted vote and transitions
    immediately on quorum outcome:
      * Candidate wins quorum       -> Leader (appends LeaderChange,
                                       populates BeginQuorumEpoch buffers)
      * Prospective wins quorum     -> Candidate at epoch + 1 (when
                                       non-disruptive; competing races
                                       go through DisruptiveBecomeCandidate)
      * Prospective loses quorum    -> Follower or Unattached (no epoch bump)
-----------------------------------------------------------*)

HandleVoteResponse(s, peer) ==
    /\ s \in AliveServers
    /\ vote_res[s][peer].active
    /\ LET res        == vote_res[s][peer]
           out        == CommonResponseOutcome(s, res.leader, res.epoch, res.error)
           members    == MembersOf(s)
           is_v       == s \in members
           add_vote   == /\ ~out.handled
                         /\ res.granted
                         /\ is_v
                         /\ \/ (out.state = "Prospective" /\ res.pre_vote)
                            \/ (out.state = "Candidate"   /\ ~res.pre_vote)
           new_grants == IF add_vote THEN out.votes_granted \union {peer} ELSE out.votes_granted
           won_prev   == /\ ~out.handled /\ out.state = "Prospective" /\ is_v
                         /\ IsQuorum(new_grants, members)
                         \* NOT PART OF THE PROTOCOL: stones-vs-ripples split (competing branch is DisruptiveBecomeCandidate)
                         /\ ~(\E p \in AliveServers : state[p] = "Candidate")
                         /\ ~BqeComingFromLeader(s)
           lost_prev  == /\ ~out.handled /\ out.state = "Prospective" /\ is_v
                         /\ ~IsQuorum(new_grants, members)
                         \* NOT PART OF THE PROTOCOL: RPC/election timeout abstraction via PotentialVotesWith
                         /\ ~IsQuorum(PotentialVotesWith(s, members, peer, new_grants), members)
           won_elec   == /\ ~out.handled /\ out.state = "Candidate" /\ is_v
                         /\ IsQuorum(new_grants, members)
           new_log    == IF won_elec THEN Append(log[s], MkLeaderChange(out.epoch)) ELSE log[s]
           next_st    == CASE won_elec  -> "Leader"
                           [] won_prev  -> "Candidate"
                           [] lost_prev -> IF out.leader # Nil THEN "Follower" ELSE "Unattached"
                           [] OTHER     -> out.state
           next_ep    == IF won_prev THEN out.epoch + 1 ELSE out.epoch
           next_ld    == CASE won_elec  -> s
                           [] won_prev  -> Nil
                           [] OTHER     -> out.leader
           next_vf    == CASE won_elec  -> Nil
                           [] won_prev  -> s
                           [] OTHER     -> out.voted_for
           next_vg    == CASE won_elec \/ lost_prev -> {}
                           [] won_prev              -> {s}
                           [] OTHER                 -> new_grants
           next_va    == CASE won_elec \/ lost_prev -> {}
                           [] won_prev              -> {s}
                           [] OTHER                 -> out.vote_asked
           next_hf    == IF won_elec \/ won_prev \/ lost_prev THEN FALSE ELSE out.has_fetched
           lost_lead  == ~won_elec /\ ~won_prev /\ ~lost_prev /\ out.lost_lead
           reset_conn == out.transitioned \/ won_elec \/ won_prev \/ lost_prev
       IN /\ state'         = [state         EXCEPT ![s] = next_st]
          /\ epoch'         = [epoch         EXCEPT ![s] = next_ep]
          /\ leader'        = [leader        EXCEPT ![s] = next_ld]
          /\ voted_for'     = [voted_for     EXCEPT ![s] = next_vf]
          /\ votes_granted' = [votes_granted EXCEPT ![s] = next_vg]
          /\ vote_asked'    = [vote_asked    EXCEPT ![s] = next_va]
          /\ has_fetched'   = [has_fetched   EXCEPT ![s] = next_hf]
          /\ log'           = [log           EXCEPT ![s] = new_log]
          \* New leader starts with unknown HWM (0) until it commits in its own epoch (KRaft LeaderState).
          /\ hwm'           = [hwm           EXCEPT ![s] = IF won_elec THEN (IF members = {s} THEN Len(new_log) ELSE 0) ELSE hwm[s]]
          /\ match_index'   = IF won_elec \/ lost_lead THEN [match_index EXCEPT ![s] = ZeroMatchMap] ELSE match_index
          /\ pending_ack'   = IF lost_lead THEN [pending_ack EXCEPT ![s] = {}] ELSE pending_ack
          /\ val_status'    = IF lost_lead
                              THEN [v \in Value |-> IF v \in pending_ack[s] THEN "NegAcked" ELSE val_status[v]]
                              ELSE val_status
          \* Modeling shortcut: bundles initial BQE fan-out into the leadership transition.
          /\ bqe_buf'       = IF won_elec
                              THEN [bqe_buf EXCEPT ![s] =
                                       [p \in Server |->
                                           IF p \in (members \ {s}) /\ CanReach(s, p)
                                           THEN out.epoch ELSE bqe_buf[s][p]]]
                              ELSE bqe_buf
          /\ fetch_res'     = IF reset_conn THEN [fetch_res EXCEPT ![s] = NoFetchRes] ELSE fetch_res
          /\ vote_res'      = IF reset_conn
                              THEN [vote_res EXCEPT ![s] = EmptyVoteRow]
                              ELSE [vote_res EXCEPT ![s][peer] = NoVoteRes]
    /\ UNCHANGED <<voters, can_reach, budgetVars>>

(* ---------------------------------------------------------
    ACTION: ConcludePreVote

    Concludes a Prospective voter's pre-vote round when the outcome
    is decided outside HandleVoteResponse (for example, on a 1-node
    cluster, after a link drop makes quorum unattainable, or after
    a half-failed Vote RPC drops the response).

    Advances to Candidate at epoch + 1 on a non-disruptive win, or
    returns to Follower / Unattached without bumping epoch on loss.
-----------------------------------------------------------*)

ConcludePreVote(s) ==
    /\ state[s] = "Prospective"
    /\ LET members == MembersOf(s)
           won     == IsQuorum(votes_granted[s], members)
           \* NOT PART OF THE PROTOCOL: RPC/election timeout abstraction via PotentialVotes
           lost    == ~won /\ ~IsQuorum(PotentialVotes(s, members), members)
       IN /\ s \in members
          \* NOT PART OF THE PROTOCOL: stones-vs-ripples split (competing branch is DisruptiveBecomeCandidate)
          /\ \/ (won /\ ~(\E p \in AliveServers : state[p] = "Candidate") /\ ~BqeComingFromLeader(s))
             \/ lost
          /\ state'         = [state         EXCEPT ![s] = IF won THEN "Candidate" ELSE IF leader[s] # Nil THEN "Follower" ELSE "Unattached"]
          /\ epoch'         = [epoch         EXCEPT ![s] = IF won THEN epoch[s] + 1 ELSE epoch[s]]
          /\ leader'        = [leader        EXCEPT ![s] = IF won THEN Nil          ELSE leader[s]]
          /\ voted_for'     = [voted_for     EXCEPT ![s] = IF won THEN s            ELSE voted_for[s]]
          /\ votes_granted' = [votes_granted EXCEPT ![s] = IF won THEN {s}          ELSE {}]
          /\ vote_asked'    = [vote_asked    EXCEPT ![s] = IF won THEN {s}          ELSE {}]
          /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
          /\ ResetConnections(s)
    /\ UNCHANGED <<logVars, leaderVars, can_reach, bqe_buf, val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: BecomeLeader

    Promotes a Candidate voter s that already holds a quorum of
    standard votes (e.g., a 1-node cluster or a Candidate whose
    quorum was met before HandleVoteResponse transitioned it) to
    Leader. Appends LeaderChange(epoch[s]), initializes volatile
    hwm to 0 (unknown until commit in epoch[s], or Len(new_log)
    if solo), and populates BeginQuorumEpoch buffers for reachable
    voters.
-----------------------------------------------------------*)

BecomeLeader(s) ==
    /\ state[s] = "Candidate"
    /\ LET members == MembersOf(s)
           entry   == MkLeaderChange(epoch[s])
           new_log == Append(log[s], entry)
       IN /\ s \in members
          /\ IsQuorum(votes_granted[s], members)
          /\ state'         = [state         EXCEPT ![s] = "Leader"]
          /\ leader'        = [leader        EXCEPT ![s] = s]
          /\ voted_for'     = [voted_for     EXCEPT ![s] = Nil]
          /\ votes_granted' = [votes_granted EXCEPT ![s] = {}]
          /\ vote_asked'    = [vote_asked    EXCEPT ![s] = {}]
          /\ has_fetched'   = [has_fetched   EXCEPT ![s] = FALSE]
          /\ log'           = [log           EXCEPT ![s] = new_log]
          \* New leader starts with unknown HWM (0) until it commits in its own epoch (KRaft LeaderState).
          /\ hwm'           = [hwm           EXCEPT ![s] = IF members = {s} THEN Len(new_log) ELSE 0]
          /\ match_index'   = [match_index   EXCEPT ![s] = ZeroMatchMap]
          \* Modeling shortcut: bundles initial BQE fan-out into the leadership transition.
          /\ bqe_buf'       = [bqe_buf       EXCEPT ![s] =
                                  [p \in Server |->
                                      IF p \in (members \ {s}) /\ CanReach(s, p)
                                      THEN epoch[s]
                                      ELSE bqe_buf[s][p]]]
          /\ ResetConnections(s)
    /\ UNCHANGED <<epoch, voters, pending_ack, can_reach, val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: SendBeginQuorumEpoch

    Leader ldr enqueues its current epoch into the 1-slot
    BeginQuorumEpoch buffer bqe_buf[ldr][peer] for a reachable
    member peer that has not yet recognized ldr in epoch[ldr].
-----------------------------------------------------------*)

SendBeginQuorumEpoch(ldr, peer) ==
    /\ state[ldr] = "Leader"
    /\ peer \in MembersOf(ldr) \ {ldr}
    /\ bqe_buf[ldr][peer] = Nil
    \* NOT PART OF THE PROTOCOL (state-space / no-op pruning): replaces local bqe_acked
    \* tracking and skips undeliverable/no-op sends. Note: 1-way BQE omits BQE response fencing.
    /\ peer \in AliveServers
    /\ CanReach(ldr, peer)
    /\ (epoch[peer] < epoch[ldr] \/ (epoch[peer] = epoch[ldr] /\ leader[peer] # ldr))
    /\ bqe_buf' = [bqe_buf EXCEPT ![ldr][peer] = epoch[ldr]]
    /\ UNCHANGED <<quorumVars, logVars, leaderVars, can_reach, fetch_res, vote_res,
                   val_status, budgetVars>>

(* ---------------------------------------------------------
    ACTION: HandleBeginQuorumEpoch

    Server peer consumes a buffered BeginQuorumEpoch from ldr
    (unconditionally clearing the 1-slot buffer even if stale).
    Applies CommonResponseOutcome to transition to Follower of
    ldr (or IllegalState on conflicting leaders in the same epoch),
    NegAcking pending writes if peer lost leadership.
-----------------------------------------------------------*)

HandleBeginQuorumEpoch(ldr, peer) ==
    /\ peer \in AliveServers
    /\ bqe_buf[ldr][peer] # Nil
    /\ LET bqe_ep == bqe_buf[ldr][peer]
           out    == CommonResponseOutcome(peer, ldr, bqe_ep, Nil)
       IN /\ ApplyQuorumOutcome(peer, out)
          /\ match_index' = IF out.lost_lead THEN [match_index EXCEPT ![peer] = ZeroMatchMap] ELSE match_index
          /\ pending_ack' = IF out.lost_lead THEN [pending_ack EXCEPT ![peer] = {}] ELSE pending_ack
          /\ val_status'  = IF out.lost_lead
                            THEN [v \in Value |-> IF v \in pending_ack[peer] THEN "NegAcked" ELSE val_status[v]]
                            ELSE val_status
          /\ fetch_res'   = IF out.transitioned THEN [fetch_res EXCEPT ![peer] = NoFetchRes] ELSE fetch_res
          /\ vote_res'    = IF out.transitioned THEN [vote_res  EXCEPT ![peer] = EmptyVoteRow] ELSE vote_res
          /\ bqe_buf'     = [bqe_buf EXCEPT ![ldr][peer] = Nil]
    /\ UNCHANGED <<logVars, can_reach, budgetVars>>

(* ---------------------------------------------------------
    ACTION: CallFetch

    Step 1 of the 2-step Fetch RPC: a Follower fetches strictly
    from its known leader (matching KRaft), while an Unattached
    voter or observer probes peers with a newer leader or epoch
    (matching pollUnattached; observers leave Follower via
    ObserverFetchTimeout, voters discover higher epochs via
    Pre-Vote or BeginQuorumEpoch).

    Peer immediately validates the epoch and fetch position,
    updates match_index (for both voters and observers), advances
    hwm on voter fetches, PosAcks committed writes, resigns if
    advancing hwm commits leader self-removal (CommitsSelfRemoval),
    and stores the response in fetch_res[s] if peer -> s is up.
-----------------------------------------------------------*)

CallFetch(s, peer) ==
    /\ s \in AliveServers /\ s # peer
    /\ state[s] \in {"Follower", "Unattached"}
    /\ (state[s] = "Follower" => peer = leader[s])
    /\ fetch_res[s].result = "None"
    \* NOT PART OF THE PROTOCOL (2-step RPC & state-space / no-op pruning):
    \* skips undeliverable calls and suppresses no-op heartbeat/probe Fetches.
    /\ peer \in AliveServers
    /\ CanReach(s, peer)
    /\ (state[s] = "Unattached" => PeerHasNewLeaderOrEpoch(s, peer))
    /\ FetchNeeded(s, peer)
    /\ LET fetch_off == Len(log[s]) + 1
           last_ep   == LastEpoch(log[s])
           err       == CASE epoch[s] < epoch[peer]    -> "FencedLeaderEpoch"
                          [] epoch[s] > epoch[peer]    -> "UnknownLeader"
                          [] state[peer] # "Leader"    -> "NotLeader"
                          [] OTHER                     -> Nil
       IN LET valid_pos == err = Nil /\ ValidFetchPosition(log[peer], fetch_off, last_ep)
              diverging == err = Nil /\ ~valid_pos
              end       == IF diverging THEN EndOffsetForEpoch(log[peer], last_ep) ELSE [offset |-> 0, epoch |-> 0]
              has_e     == valid_pos /\ fetch_off <= Len(log[peer])
              entry     == IF has_e THEN log[peer][fetch_off] ELSE DummyEntry
              \* LeaderState.updateReplicaState tracks endOffset for both voters and observers,
              \* but only advances HWM when the fetching replica is a voter.
              new_match == IF valid_pos
                           THEN [match_index[peer] EXCEPT ![s] = fetch_off - 1]
                           ELSE match_index[peer]
              is_member == valid_pos /\ s \in MembersOf(peer)
              new_hwm   == IF is_member THEN NewHwm(peer, new_match) ELSE hwm[peer]
              advanced  == valid_pos /\ new_hwm > hwm[peer]
              resigns   == advanced /\ CommitsSelfRemoval(peer, new_hwm)
              committed_vals ==
                  IF advanced
                  THEN { log[peer][i].value :
                           i \in { j \in 1..Len(log[peer]) :
                                      j > hwm[peer] /\ j <= new_hwm /\ log[peer][j].cmd = "Append" } }
                  ELSE {}
              to_pos_ack == pending_ack[peer] \intersect committed_vals
              to_neg_ack == IF resigns THEN pending_ack[peer] \ to_pos_ack ELSE {}
              res        == [source         |-> peer,
                             epoch          |-> epoch[peer],
                             leader         |-> IF resigns THEN Nil ELSE leader[peer],
                             result         |-> IF err # Nil THEN "NotOk" ELSE IF diverging THEN "Diverging" ELSE "Ok",
                             error          |-> err,
                             fetch_offset   |-> fetch_off,
                             has_entry      |-> has_e,
                             entry          |-> entry,
                             hwm            |-> IF valid_pos THEN Min2(new_hwm, fetch_off) ELSE 0,
                             div_epoch      |-> IF diverging THEN end.epoch ELSE 0,
                             div_end_offset |-> IF diverging THEN end.offset + 1 ELSE 0]
          IN /\ state'       = IF resigns THEN [state     EXCEPT ![peer] = "Resigned"] ELSE state
             /\ voted_for'   = IF resigns THEN [voted_for EXCEPT ![peer] = Nil]        ELSE voted_for
             /\ hwm'         = IF resigns THEN [hwm       EXCEPT ![peer] = 0]
                               ELSE IF valid_pos THEN [hwm EXCEPT ![peer] = new_hwm] ELSE hwm
             /\ match_index' = IF resigns THEN [match_index EXCEPT ![peer] = ZeroMatchMap]
                               ELSE IF valid_pos THEN [match_index EXCEPT ![peer] = new_match] ELSE match_index
             /\ pending_ack' = IF resigns THEN [pending_ack EXCEPT ![peer] = {}]
                               ELSE IF advanced THEN [pending_ack EXCEPT ![peer] = @ \ to_pos_ack] ELSE pending_ack
             /\ val_status'  = IF advanced
                               THEN [v \in Value |->
                                        IF v \in to_pos_ack THEN "PosAcked"
                                        ELSE IF v \in to_neg_ack THEN "NegAcked"
                                        ELSE val_status[v]]
                               ELSE val_status
             /\ fetch_res'   = [fetch_res EXCEPT ![s] = IF CanReach(peer, s) THEN res ELSE NoFetchRes]
             /\ UNCHANGED <<epoch, leader, has_fetched, votes_granted, vote_asked,
                            log, voters, can_reach, vote_res, bqe_buf, budgetVars>>

(* ---------------------------------------------------------
    ACTION: HandleFetchResponse

    Step 2 of the 2-step Fetch RPC: server s consumes fetch_res[s]
    (unconditionally clearing the slot). Runs CommonResponseOutcome
    for epoch/leader discovery, then if s is a Follower matching
    the response's leader and epoch:
      * Ok        -> appends the fetched entry (if any) and
                     advances hwm monotonically; updates voters
                     if the entry is a VotersCommand.
      * Diverging -> truncates log to the highest common offset
                     and refreshes cached voters.
    Both Ok and Diverging set has_fetched = TRUE (refreshing the
    KIP-996 pre-vote leader lease). Truncating below hwm or a
    decreasing non-zero hwm transitions s to "IllegalState".
-----------------------------------------------------------*)

HandleFetchResponse(s) ==
    /\ s \in AliveServers
    /\ fetch_res[s].result # "None"
    /\ LET res == fetch_res[s]
           out == CommonResponseOutcome(s, res.leader, res.epoch, res.error)
           apply_data == /\ ~out.handled
                         /\ out.state = "Follower"
                         /\ out.leader = res.source
                         /\ out.epoch = res.epoch
           append_ok  == apply_data /\ res.result = "Ok" /\ res.fetch_offset = Len(log[s]) + 1
           div_ok     == apply_data /\ res.result = "Diverging"
           new_log    == CASE append_ok /\ res.has_entry -> Append(log[s], res.entry)
                           [] div_ok -> TruncateLog(log[s], res.div_end_offset, res.div_epoch)
                           [] OTHER  -> log[s]
           \* KRaft enforces HWM monotonicity on FollowerState.updateHighWatermark and forbids truncating below HWM.
           cand_hwm   == IF append_ok /\ res.hwm > 0 THEN Min2(res.hwm, Len(new_log)) ELSE hwm[s]
           hwm_err    == (div_ok /\ Len(new_log) < hwm[s]) \/ (append_ok /\ res.hwm > 0 /\ cand_hwm < hwm[s])
           new_hwm    == IF hwm_err THEN 0 ELSE cand_hwm
           new_voters == CASE append_ok /\ res.has_entry /\ IsConfigEntry(res.entry) ->
                                  IF ReconfigEnabled THEN res.entry.members ELSE InitVoters
                           [] div_ok -> MembersOfLog(new_log)
                           [] OTHER  -> voters[s]
           \* KRaft calls resetFetchTimeoutForSuccessfulFetch (hasFetchedFromLeader = true) on both Ok and Diverging.
           final_hf   == IF ~hwm_err /\ (append_ok \/ div_ok) THEN TRUE ELSE out.has_fetched
           final_out  == IF hwm_err
                         THEN [state |-> "IllegalState", epoch |-> 0, leader |-> Nil,
                               voted_for |-> Nil, votes_granted |-> {}, vote_asked |-> {},
                               has_fetched |-> FALSE, handled |-> TRUE,
                               lost_lead |-> (state[s] = "Leader"), transitioned |-> TRUE]
                         ELSE [out EXCEPT !.has_fetched = final_hf]
       IN /\ ApplyQuorumOutcome(s, final_out)
          /\ log'         = [log EXCEPT ![s] = new_log]
          /\ hwm'         = [hwm EXCEPT ![s] = new_hwm]
          /\ voters'      = [voters EXCEPT ![s] = new_voters]
          /\ match_index' = IF final_out.lost_lead THEN [match_index EXCEPT ![s] = ZeroMatchMap] ELSE match_index
          /\ pending_ack' = IF final_out.lost_lead THEN [pending_ack EXCEPT ![s] = {}] ELSE pending_ack
          /\ val_status'  = IF final_out.lost_lead
                            THEN [v \in Value |-> IF v \in pending_ack[s] THEN "NegAcked" ELSE val_status[v]]
                            ELSE val_status
          /\ fetch_res'   = [fetch_res EXCEPT ![s] = NoFetchRes]
          /\ vote_res'    = IF final_out.transitioned THEN [vote_res EXCEPT ![s] = EmptyVoteRow] ELSE vote_res
    /\ UNCHANGED <<can_reach, bqe_buf, budgetVars>>

\* ****************************************************
\* TYPE CORRECTNESS
\* ****************************************************

TypeOK ==
    /\ state         \in [Server -> States]
    /\ epoch         \in [Server -> 0..MaxEpochType]
    /\ leader        \in [Server -> Server \cup {Nil}]
    /\ voted_for     \in [Server -> Server \cup {Nil}]
    /\ log           \in [Server -> Seq(LogEntry)]
    /\ hwm           \in [Server -> 0..MaxLogLen]
    /\ voters        \in [Server -> VotersType]
    /\ has_fetched   \in [Server -> BOOLEAN]
    /\ votes_granted \in [Server -> SUBSET Server]
    /\ vote_asked    \in [Server -> SUBSET Server]
    /\ match_index   \in [Server -> [Server -> 0..MaxLogLen]]
    /\ pending_ack   \in [Server -> SUBSET Value]
    /\ can_reach     \in [Server -> SUBSET Server]
    /\ fetch_res     \in [Server -> FetchResType]
    /\ vote_res      \in [Server -> [Server -> VoteResType]]
    /\ bqe_buf       \in [Server -> [Server -> (0..MaxEpochType) \cup {Nil}]]
    /\ val_status    \in [Value  -> {"NotSent", "Pending", "PosAcked", "NegAcked"}]
    /\ perturb_ctr   \in 0..MaxPerturbations
    /\ reconfig_ctrs \in [add: 0..MaxAddReconfigs,
                          remove: 0..MaxRemoveReconfigs,
                          next_id: 2..(2 + MaxAddReconfigs + MaxRemoveReconfigs)]
    /\ \A s \in Server : Len(log[s]) <= MaxLogLen
    /\ \A s \in Server : hwm[s] <= Len(log[s])

\* ****************************************************
\* INVARIANTS
\* ****************************************************

\* INV: NoIllegalState
\* No server may hit a KRaft consistency or HWM monotonicity assertion failure.
NoIllegalState ==
    ~\E s \in Server : state[s] = "IllegalState"

\* INV: ElectionSafety
\* No two alive servers may recognize different leaders in the same epoch.
ElectionSafety ==
    ~\E s1, s2 \in AliveServers :
        /\ s1 # s2
        /\ leader[s1] # Nil /\ leader[s2] # Nil
        /\ leader[s1] # leader[s2]
        /\ epoch[s1] = epoch[s2]

\* INV: LogMatching
\* Full Raft Log Matching (checks uncommitted entries as well as committed).
LogMatching ==
    \A s1, s2 \in AliveServers :
        \A i \in (1..Len(log[s1])) \intersect (1..Len(log[s2])) :
            log[s1][i].epoch = log[s2][i].epoch =>
                \A j \in 1..i : log[s1][j] = log[s2][j]

\* INV: StateMachineSafety
\* Every committed log index agrees across all alive servers up to their common HWM.
StateMachineSafety ==
    \A s1, s2 \in AliveServers :
        LET m == Min2(hwm[s1], hwm[s2])
        IN \A i \in 1..m : log[s1][i] = log[s2][i]

IsCurrentLeader(s) ==
    /\ s \in AliveServers
    /\ state[s] = "Leader"
    /\ ~\E s2 \in AliveServers : epoch[s2] > epoch[s]

ValueInLog(s, v) ==
    \E i \in 1..Len(log[s]) : log[s][i].cmd = "Append" /\ log[s][i].value = v

\* INV: LeaderCompleteness
\* Every positively acknowledged value is present in every non-stale leader's log.
LeaderCompleteness ==
    \A v \in Value :
        val_status[v] = "PosAcked" =>
            \A s \in AliveServers : IsCurrentLeader(s) => ValueInLog(s, v)

\* INV: Durability
\* Every positively acknowledged value exists on at least one live voter.
Durability ==
    \A v \in Value :
        val_status[v] = "PosAcked" =>
            \E s \in AliveServers : IsVoter(s) /\ ValueInLog(s, v)

\* INV: ValidRolesAndStates
\* Per-server role, cached voter set, and quorum-state fields stay consistent.
ValidRolesAndStates ==
    /\ \A s \in Server : voters[s] = MembersOfLog(log[s])
    /\ \A s \in AliveServers :
        /\ IsObserver(s) => state[s] \in {"Leader", "Follower", "Unattached", "Resigned"}
        /\ state[s] = "Unattached" => leader[s] = Nil
        /\ state[s] = "Leader"     => leader[s] = s
        /\ state[s] = "Follower"   => (leader[s] # Nil /\ leader[s] # s)
        /\ state[s] # "Leader"     => pending_ack[s] = {}
        /\ votes_granted[s] # {}   => state[s] \in {"Prospective", "Candidate"}
        /\ vote_asked[s] # {}      => state[s] \in {"Prospective", "Candidate"}
        /\ has_fetched[s]          => state[s] = "Follower"

\* INV: NoDisruptiveElection (for FollowerPartitionSpec)
\* When InitLeader retains a quorum and only follower-side partitions/heals occur,
\* KIP-996 prevents any epoch inflation or leader step-down.
NoDisruptiveElection ==
    /\ state[InitLeader] = "Leader"
    /\ \A s \in AliveServers : epoch[s] = 1

\* ****************************************************
\* LIVENESS
\* ****************************************************

\* Every pending client write is eventually positively or negatively acknowledged.
ValuesEventuallyAcked ==
    \A v \in Value :
        (val_status[v] = "Pending") ~> (val_status[v] \in {"PosAcked", "NegAcked"})

\* Stronger variant for FollowerPartitionSpec: no write fails when InitLeader keeps quorum.
ValuesEventuallyPosAcked ==
    \A v \in Value :
        (val_status[v] = "Pending") ~> (val_status[v] = "PosAcked")

\* Active Leader that has committed in its current epoch with a connected quorum
\* of followers holding active fetch leases in the same epoch.
IsFunctionalLeader(s) ==
    /\ s \in AliveServers
    /\ state[s] = "Leader"
    /\ LeaderHasCommittedInCurrentEpoch(s)
    /\ LET members == MembersOf(s)
           synced  == { m \in members :
                          /\ m \in AliveServers
                          /\ (m = s \/ Connected(s, m))
                          /\ leader[m] = s
                          /\ epoch[m] = epoch[s]
                          /\ (m = s \/ has_fetched[m])
                          /\ s \in MembersOf(m) }
       IN s \in members /\ IsQuorum(synced, members)

FunctionalLeaderExists ==
    \E s \in AliveServers : IsFunctionalLeader(s)

\* Once finite perturbations finish, a functional leader stays elected without livelock.
LeaderStabilizes ==
    <>[]FunctionalLeaderExists

EventuallyLeaderElected ==
    ~FunctionalLeaderExists ~> FunctionalLeaderExists

\* No server remains permanently stuck in any transient election state.
NotStuckInProspective ==
    \A s \in Server :
        (state[s] = "Prospective") ~> (state[s] # "Prospective")

NoStuckTransientState ==
    \A s \in Server :
        /\ (state[s] = "Prospective") ~> (state[s] # "Prospective")
        /\ (state[s] = "Candidate")   ~> (state[s] # "Candidate")
        /\ (state[s] = "Resigned")    ~> (state[s] # "Resigned")

\* Every reconfiguration command stabilizes as committed across all connected
\* members of the functional leader's config, or truncated from all of them.
ConfigCommittedOn(s, cid) ==
    \E i \in 1..Len(log[s]) :
        IsConfigEntry(log[s][i]) /\ log[s][i].id = cid /\ hwm[s] >= i

ConfigAbsentOn(s, cid) ==
    ~\E i \in 1..Len(log[s]) :
        IsConfigEntry(log[s][i]) /\ log[s][i].id = cid

ConfigSettled(cid) ==
    \E s \in AliveServers :
        /\ IsFunctionalLeader(s)
        /\ LET members   == MembersOf(s)
               reachable == { m \in members :
                                 m \in AliveServers /\ (m = s \/ Connected(s, m)) }
           IN \/ \A m \in reachable : ConfigCommittedOn(m, cid)
              \/ \A m \in reachable : ConfigAbsentOn(m, cid)

ReconfigurationNotStuck ==
    \A cid \in 2..(1 + MaxAddReconfigs + MaxRemoveReconfigs) :
        <>[]ConfigSettled(cid)

\* ****************************************************
\* INIT, NEXT and SPEC
\* ****************************************************

InitEntry == MkInitEntry(InitVoters)

Init ==
    /\ state         = [s \in Server |-> IF s = InitLeader THEN "Leader"
                                         ELSE IF s \in InitVoters THEN "Follower"
                                         ELSE "NotStarted"]
    /\ epoch         = [s \in Server |-> IF s \in InitVoters THEN 1 ELSE 0]
    /\ leader        = [s \in Server |-> IF s \in InitVoters THEN InitLeader ELSE Nil]
    /\ voted_for     = [s \in Server |-> Nil]
    /\ log           = [s \in Server |-> IF s \in InitVoters THEN <<InitEntry>> ELSE <<>>]
    /\ hwm           = [s \in Server |-> IF s \in InitVoters THEN 1 ELSE 0]
    /\ voters        = [s \in Server |-> IF s \in InitVoters THEN InitVoters ELSE {}]
    /\ has_fetched   = [s \in Server |-> s \in (InitVoters \ {InitLeader})]
    /\ votes_granted = [s \in Server |-> {}]
    /\ vote_asked    = [s \in Server |-> {}]
    /\ match_index   = [s \in Server |->
                           IF s = InitLeader
                           THEN [p \in Server |-> IF p \in InitVoters THEN 1 ELSE 0]
                           ELSE ZeroMatchMap]
    /\ pending_ack   = [s \in Server |-> {}]
    /\ can_reach     = [s \in Server |-> IF s \in InitVoters THEN InitVoters \ {s} ELSE {}]
    /\ fetch_res     = [s \in Server |-> NoFetchRes]
    /\ vote_res      = [s \in Server |-> [p \in Server |-> NoVoteRes]]
    /\ bqe_buf       = [s \in Server |-> [p \in Server |-> Nil]]
    /\ val_status    = [v \in Value  |-> "NotSent"]
    /\ perturb_ctr   = 0
    /\ reconfig_ctrs = [add |-> 0, remove |-> 0, next_id |-> 2]

Stones ==
    \/ \E s \in Server : \E T \in (SUBSET (Server \ {s})) \ {{}} : DropServerLinks(s, T)
    \/ \E S \in ClusterCuts : PartitionCluster(S)
    \/ \E a \in Server : \E b \in Server \ {a} : HealLink(a, b)
    \/ \E s \in Server :
        \/ RestartWithState(s)
        \/ CrashLoseState(s)
        \/ SpuriousTimeout(s)
        \/ SpuriousLeaderResign(s)
        \/ DisruptiveBecomeCandidate(s)
        \/ StartNewServer(s)
        \/ \E v \in Value  : ClientWrite(s, v)
        \/ \E t \in Server \ {s} : AddVoter(s, t)
        \/ \E t \in Server : RemoveVoter(s, t)

Ripples ==
    \E s \in Server :
        \/ CheckQuorumResign(s)
        \/ FollowerFetchTimeout(s)
        \/ ObserverFetchTimeout(s)
        \/ ElectionTimeout(s)
        \/ ResignedTimeout(s)
        \/ ConcludePreVote(s)
        \/ BecomeLeader(s)
        \/ HandleFetchResponse(s)
        \/ \E peer \in Server \ {s} :
            \/ CallVote(s, peer)
            \/ HandleVoteResponse(s, peer)
            \/ SendBeginQuorumEpoch(s, peer)
            \/ HandleBeginQuorumEpoch(s, peer)
            \/ CallFetch(s, peer)

Next == Stones \/ Ripples

\* Single-server local state transitions (mutually exclusive per server s)
ServerLocalRipple(s) ==
    \/ CheckQuorumResign(s)
    \/ ObserverFetchTimeout(s)
    \/ ResignedTimeout(s)
    \/ ConcludePreVote(s)
    \/ BecomeLeader(s)

StartElectionRipple(s) ==
    \/ FollowerFetchTimeout(s)
    \/ ElectionTimeout(s)

Fairness ==
    \A s \in Server :
        /\ WF_vars(ServerLocalRipple(s))
        \* Strong fairness on election start so a server with a higher log or expired
        \* fetch timer always gets a turn after another server's failed pre-vote.
        /\ SF_vars(StartElectionRipple(s))
        /\ WF_vars(HandleFetchResponse(s))
        /\ WF_vars(\E peer \in Server \ {s} : CallVote(s, peer))
        /\ WF_vars(\E peer \in Server \ {s} : HandleVoteResponse(s, peer))
        /\ WF_vars(\E peer \in Server \ {s} : SendBeginQuorumEpoch(s, peer))
        /\ WF_vars(\E ldr  \in Server \ {s} : HandleBeginQuorumEpoch(ldr, s))
        \* Per-peer WF on Fetch covers leader replication and Unattached probing (voters & observers).
        /\ \A peer \in Server \ {s} : WF_vars(CallFetch(s, peer))

Spec         == Init /\ [][Next]_vars
LivenessSpec == Init /\ [][Next]_vars /\ Fairness

\* Scenario-specific specifications (restrict Stones only; Ripples and Fairness are unchanged):

\* 1. Follower-only partitions keeping InitLeader's quorum intact (verifies KIP-996
\*    non-disruption under permanent partial partitions and follower isolation + heal).
FollowerPartitionStones ==
    \/ \E s \in Server : \E T \in (SUBSET (Server \ {s})) \ {{}} :
           /\ LeaderHasQuorumUnder(InitLeader, DropServerLinksReach(s, T))
           /\ DropServerLinks(s, T)
    \/ \E S \in ClusterCuts :
           /\ LeaderHasQuorumUnder(InitLeader, PartitionClusterReach(S, AliveServers \ S))
           /\ PartitionCluster(S)
    \/ \E a \in Server : \E b \in Server \ {a} : HealLink(a, b)
    \/ \E s \in Server : \E v \in Value : ClientWrite(s, v)

FollowerPartitionSpec == Init /\ [][FollowerPartitionStones \/ Ripples]_vars /\ Fairness

\* 2. Network-fault-only specification (link drops, cuts, heals, and writes; omits crashes,
\*    restarts, spurious timeouts, and DisruptiveBecomeCandidate) for fast exhaustive 4-node
\*    safety + liveness verification.
NetworkFaultStones ==
    \/ \E s \in Server : \E T \in (SUBSET (Server \ {s})) \ {{}} : DropServerLinks(s, T)
    \/ \E S \in ClusterCuts : PartitionCluster(S)
    \/ \E a \in Server : \E b \in Server \ {a} : HealLink(a, b)
    \/ \E s \in Server : \E v \in Value : ClientWrite(s, v)

NetworkFaultLivenessSpec == Init /\ [][NetworkFaultStones \/ Ripples]_vars /\ Fairness

=============================================================================
