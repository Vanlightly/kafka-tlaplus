----------------------- MODULE consumer_group_protocol -----------------------
(*
    Apache Kafka Consumer Group Protocol (KIP-848 + KIP-1082) Specification.

    Audited against Apache Kafka trunk:
      * Coordinator: GroupMetadataManager.java, ConsumerGroup.java,
        ModernGroup.java, ConsumerGroupMember.java, CurrentAssignmentBuilder.java,
        TargetAssignmentBuilder.java, TargetAssignmentRecordsBuilder.java,
        MemberState.java (coordinator).
      * Client: AbstractMembershipManager.java, ConsumerMembershipManager.java,
        AbstractHeartbeatRequestManager.java, ConsumerHeartbeatRequestManager.java,
        HeartbeatRequestState.java, MemberState.java (client).

    Models:
      * 2-step non-atomic Heartbeat RPCs (CallHeartbeat -> HandleHeartbeatResponse)
        with per-client bounded response slots (hb_res[c] and leave_res[c]),
        plus explicit request-drop and response-drop network fault stones.
        No global message bag or history variable.
      * Client-generated member IDs (KIP-1082) modeled via fixed-domain
        (client, incarnation) slots so leave/fence/rejoin preserve member ID
        while crashes allocate a new incarnation, enabling symmetry reduction
        and flat packed encoding in warpspec.
      * Server-side CurrentAssignmentBuilder state machine
        (Stable / UnrevokedPartitions / UnreleasedPartitions), previousMemberEpoch
        lost-response tolerance, non-fencing FencedMemberEpochException, and
        toggleable asynchronous offloaded target assignment (OffloadAssignor).
      * Client-side ConsumerMembershipManager state machine (all states including
        async Fenced/PrepareLeaving/Reconciling/Stale callbacks), exact
        LocalAssignment.localEpoch bisimulation, SentFields diffing/reset, and
        partial-resolution reconciliation under client metadata lag.
      * Toggleable topic/partition metadata changes (CreateTopic, AddPartition,
        DeleteTopic) with coordinator metadata-hash refresh and client metadata lag.
      * Strict "control the stones, not the ripples" liveness discipline:
        perturbations are budgeted and unfair; protocol progress actions are
        unbudgeted and fair, yielding a finite state space for exhaustive
        BFS safety and liveness verification in both TLC and warpspec.
*)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    Clients,                  \* Finite set of consumer client hosts (e.g. {c1, c2})
    NumTopics,                \* Number of topics (1..NumTopics)
    MaxPartitionsPerTopic,    \* Maximum partition count per topic (>= 1)
    InitPartitionsPerTopic,   \* Initial partition count per topic (0..MaxPartitionsPerTopic)
    MaxPerturbations,         \* Unified budget for perturbation "stones"
    MaxCrashes,               \* Maximum crash/restart incarnations per client (0..MaxPerturbations)
    AllowMetadataChanges,     \* TRUE enables CreateTopic, AddPartition, DeleteTopic & client metadata lag
    OffloadAssignor,          \* TRUE enables async offloaded target assignment computation (Kafka default)
    AssignorMode,             \* "Any" (arbitrary valid), "Balanced" (all balanced), or "Uniform" (deterministic round-robin)
    FixOwnedPartitionsReport, \* FALSE = Apache Kafka trunk (reports currentAssignment only; exposes Issue #1)
                              \* TRUE  = report current \cup target \cup active-reconciling partitions
    FixStaleFencedTransition, \* FALSE = Apache Kafka trunk (transitionToFenced lacks STALE guard; exposes Issue #2)
                              \* TRUE  = ignore fencing errors while in Stale/Fatal
    Nil                       \* Model value representing absence

ASSUME NumTopics \in Nat /\ NumTopics >= 1
ASSUME MaxPartitionsPerTopic \in Nat /\ MaxPartitionsPerTopic >= 1
ASSUME InitPartitionsPerTopic \in 0..MaxPartitionsPerTopic
ASSUME MaxPerturbations \in Nat
ASSUME MaxCrashes \in 0..MaxPerturbations
ASSUME AllowMetadataChanges \in BOOLEAN
ASSUME OffloadAssignor \in BOOLEAN
ASSUME AssignorMode \in {"Any", "Balanced", "Uniform"}
ASSUME FixOwnedPartitionsReport \in BOOLEAN
ASSUME FixStaleFencedTransition \in BOOLEAN

\* Protocol constants (ConsumerGroupHeartbeatRequest)
JOIN_GROUP_EPOCH  == 0
LEAVE_GROUP_EPOCH == -1

\* Flat scalar domains & finite type bounds for warpspec / TypeOK
\* (Not protocol caps: if any reachable state exceeds MaxGroupEpoch, TLC fails TypeOK
\* and warpspec exits 75 with encoding_overflow rather than silently truncating.)
Topics        == 1..NumTopics
Incarnations  == 0..MaxCrashes
AllPartitions == 1..(NumTopics * MaxPartitionsPerTopic)
MaxGroupEpoch == 1 + Cardinality(Clients) + 2 * MaxPerturbations

TopicOf(p)   == ((p - 1) \div MaxPartitionsPerTopic) + 1
PartIdxOf(p) == ((p - 1) % MaxPartitionsPerTopic) + 1

GroupStatuses == {"Empty", "Assigning", "Reconciling", "Stable"}

CoordMemberStates == {"Stable", "UnrevokedPartitions", "UnreleasedPartitions"}

ClientStates == {
    "Unsubscribed", "Joining", "Reconciling", "Acknowledging", "Stable",
    "Fenced", "PrepareLeaving", "Leaving", "Stale", "Fatal", "IllegalState"
}

Errors == {"FencedMemberEpoch", "UnknownMemberId", "GroupIdNotFound"}

LeaveResults == {"None", "Ok", "UnknownMemberId", "GroupIdNotFound"}

\* Bisimulation of AbstractMembershipManager's LocalAssignment.localEpoch:
\*   "None"         : neither target nor current assignment exists (both NONE)
\*   "Unreconciled" : target received, current assignment is still NONE
\*   "Outdated"     : both exist, but a newer target arrived (different localEpoch)
\*   "Synced"       : both exist at the same localEpoch (reconciled iff assigned = target)
TargetSyncStates == {"None", "Unreconciled", "Outdated", "Synced"}

PendingCbTypes == {"None", "Leave", "Fenced", "Stale"}

\* Flat uniform record schemas
CoordMemberType == [
    active       : BOOLEAN,
    state        : CoordMemberStates,
    member_epoch : 0..MaxGroupEpoch,
    prev_epoch   : (-1)..MaxGroupEpoch,
    subscribed   : SUBSET Topics,
    assigned     : SUBSET AllPartitions,
    pending_rev  : SUBSET AllPartitions
]

NoCoordMember == [
    active       |-> FALSE,
    state        |-> "Stable",
    member_epoch |-> 0,
    prev_epoch   |-> -1,
    subscribed   |-> {},
    assigned     |-> {},
    pending_rev  |-> {}
]

ClientMetaType == [
    inc           : Incarnations,
    subscribed    : SUBSET Topics,
    known_topics  : SUBSET Topics,
    target_sync   : TargetSyncStates,
    pending_cb    : PendingCbTypes,
    leave_in_prog : BOOLEAN
]

ReconProcType == [
    active     : BOOLEAN,
    partitions : SUBSET AllPartitions,
    stale      : BOOLEAN,
    rejoined   : BOOLEAN
]

NoRecon == [
    active     |-> FALSE,
    partitions |-> {},
    stale      |-> FALSE,
    rejoined   |-> FALSE
]

\* Mirrors ConsumerHeartbeatRequestManager.HeartbeatState.SentFields
SentFieldsType == [
    is_reset   : BOOLEAN,
    subscribed : SUBSET Topics,
    owned      : SUBSET AllPartitions,
    ack_synced : BOOLEAN
]

SentFieldsReset == [
    is_reset   |-> TRUE,
    subscribed |-> {},
    owned      |-> {},
    ack_synced |-> FALSE
]

HbResType == [
    error        : Errors \cup {Nil},
    member_epoch : (-1)..MaxGroupEpoch,
    has_assign   : BOOLEAN,
    assignment   : SUBSET AllPartitions
]

\* Offloaded assignor snapshot (captured at schedule time; evaluated by CompleteOffloadedAssignment)
OffloadTaskType == [
    active      : BOOLEAN,
    epoch       : 0..MaxGroupEpoch,
    members     : [Clients -> SUBSET Incarnations],
    subscribed  : [Clients -> [Incarnations -> SUBSET Topics]],
    topic_parts : [Topics -> 0..MaxPartitionsPerTopic]
]

EmptyAssignMap == [c \in Clients |-> [inc \in Incarnations |-> {}]]
EmptySubMap    == [c \in Clients |-> [inc \in Incarnations |-> {}]]
EmptyMemberMap == [c \in Clients |-> {}]
ZeroTopicParts == [t \in Topics |-> 0]

NoOffloadTask == [
    active      |-> FALSE,
    epoch       |-> 0,
    members     |-> EmptyMemberMap,
    subscribed  |-> EmptySubMap,
    topic_parts |-> ZeroTopicParts
]

OwnerSlot == [c : Clients \cup {Nil}, inc : Incarnations]
NoOwner   == [c |-> Nil, inc |-> 0]
ValidOwnerSlots == { s \in OwnerSlot : s.c = Nil => s.inc = 0 }

VARIABLES
    \* Cluster topic/partition metadata
    broker_topic_parts,     \* [Topics -> 0..MaxPartitionsPerTopic] (0 = topic does not exist)

    \* Group coordinator state (ConsumerGroup + GroupMetadataManager)
    group_exists,           \* BOOLEAN (created on first epoch-0 join)
    group_epoch,            \* 1..MaxGroupEpoch
    group_status,           \* GroupStatuses
    target_epoch,           \* 1..MaxGroupEpoch
    target_assign,          \* [Clients -> [Incarnations -> SUBSET AllPartitions]]
    coord_member,           \* [Clients -> [Incarnations -> CoordMemberType]]
    part_epoch,             \* [AllPartitions -> (-1)..MaxGroupEpoch] (-1 = unowned)
    coord_topic_parts,      \* [Topics -> 0..MaxPartitionsPerTopic] (subscribed-topic metadata hash snapshot)
    metadata_refresh_needed,\* BOOLEAN (group.hasMetadataExpired)
    offload_task,           \* OffloadTaskType (in-flight async assignor run when OffloadAssignor = TRUE)
    coord_illegal,          \* BOOLEAN (TRUE if addPartitionEpochs would throw IllegalStateException)

    \* Client-side membership state (ConsumerMembershipManager)
    \* Headline fields stay top-level for concise trace diffs; secondary metadata & callbacks
    \* live in client_meta and ongoing async reconciliation lives in client_recon.
    client_state,           \* [Clients -> ClientStates]
    client_epoch,           \* [Clients -> (-1)..MaxGroupEpoch]
    client_assigned,        \* [Clients -> SUBSET AllPartitions] (currentAssignment.partitions)
    client_target,          \* [Clients -> SUBSET AllPartitions] (currentTargetAssignment.partitions)
    client_meta,            \* [Clients -> ClientMetaType]
    client_recon,           \* [Clients -> ReconProcType]

    \* Client-side heartbeat request state & bounded RPC response slots (ConsumerHeartbeatRequestManager)
    client_sent_fields,     \* [Clients -> SentFieldsType] (HeartbeatState.SentFields)
    hb_res,                 \* [Clients -> HbResType \cup {Nil}] (1-slot bounded regular HB response buffer)
    leave_res,              \* [Clients -> LeaveResults] (1-slot bounded leave HB response buffer)

    \* Perturbation budget ("stones" only)
    perturb_ctr             \* 0..MaxPerturbations

coordVars      == <<group_exists, group_epoch, group_status, target_epoch, target_assign,
                    coord_member, part_epoch, coord_topic_parts, metadata_refresh_needed,
                    offload_task, coord_illegal>>
clientMemVars  == <<client_state, client_epoch, client_assigned, client_target,
                    client_meta, client_recon>>
clientNetVars  == <<client_sent_fields, hb_res, leave_res>>
vars           == <<broker_topic_parts, coordVars, clientMemVars, clientNetVars, perturb_ctr>>

\* Symmetry set (use ONLY for safety checking, NEVER with liveness properties!)
SymmClients == Permutations(Clients)

\* ****************************************************
\* HELPERS
\* ****************************************************

TopicsOf(ps) == { t \in Topics : \E p \in ps : TopicOf(p) = t }

PartitionExists(p, tp) == PartIdxOf(p) <= tp[TopicOf(p)]

HasActiveMembers(cm) ==
    \E c \in Clients : \E inc \in Incarnations : cm[c][inc].active

ActiveSlotMap(cm) ==
    [c \in Clients |-> { inc \in Incarnations : cm[c][inc].active }]

SubscribedMap(cm) ==
    [c \in Clients |-> [inc \in Incarnations |->
        IF cm[c][inc].active THEN cm[c][inc].subscribed ELSE {}]]

\* Group subscribed topics and metadata snapshot (ModernGroup.computeMetadataHash).
GroupSubscribedTopics(cm) ==
    { t \in Topics : \E c \in Clients : \E inc \in Incarnations :
                        cm[c][inc].active /\ t \in cm[c][inc].subscribed }

MetaSnapshotFor(cm, tp) ==
    LET sub == GroupSubscribedTopics(cm)
    IN [t \in Topics |-> IF t \in sub THEN tp[t] ELSE 0]

\* ConsumerGroup.maybeUpdateGroupState()
ComputeGroupStatus(cm, g_ep, t_ep) ==
    CASE ~HasActiveMembers(cm) -> "Empty"
      [] g_ep > t_ep -> "Assigning"
      [] \E c \in Clients : \E inc \in Incarnations :
             /\ cm[c][inc].active
             /\ \/ cm[c][inc].state # "Stable"
                \/ cm[c][inc].member_epoch # t_ep -> "Reconciling"
      [] OTHER -> "Stable"

\* ConsumerGroup.maybeUpdatePartitionEpoch(oldMember, newMember)
\* Step 1 removes oldMember's owned partitions whose recorded epoch equals oldMember.member_epoch.
\* Step 2 checks addPartitionEpochs's precondition (prev = -1 \/ prev < newMember.member_epoch)
\*        and writes newMember.member_epoch for newMember's assigned \cup pending_rev.
PartEpochAfterRemove(pe, old_m) ==
    IF ~old_m.active
    THEN pe
    ELSE [p \in AllPartitions |->
            IF (p \in old_m.assigned \/ p \in old_m.pending_rev) /\ pe[p] = old_m.member_epoch
            THEN -1
            ELSE pe[p]]

AddPartEpochConflict(pe_after_rem, new_m) ==
    /\ new_m.active
    /\ \E p \in AllPartitions :
           /\ (p \in new_m.assigned \/ p \in new_m.pending_rev)
           /\ pe_after_rem[p] # -1
           /\ pe_after_rem[p] >= new_m.member_epoch

UpdatePartEpochs(pe, old_m, new_m) ==
    LET pe1 == PartEpochAfterRemove(pe, old_m)
    IN IF ~new_m.active
       THEN pe1
       ELSE [p \in AllPartitions |->
                IF p \in new_m.assigned \/ p \in new_m.pending_rev
                THEN new_m.member_epoch
                ELSE pe1[p]]

\* Valid target assignment predicate (TargetAssignmentBuilder / PartitionAssignor).
\* Assigns every existing partition of every subscribed topic to exactly one active
\* member subscribed to that topic.
IsValidOwnerMap(owner, mem_map, sub_map, tp) ==
    /\ \A p \in AllPartitions :
        LET t == TopicOf(p)
        IN IF PartitionExists(p, tp) /\
              \E c \in Clients : \E inc \in mem_map[c] : t \in sub_map[c][inc]
           THEN /\ owner[p].c # Nil
                /\ owner[p].inc \in mem_map[owner[p].c]
                /\ t \in sub_map[owner[p].c][owner[p].inc]
           ELSE owner[p] = NoOwner
    /\ (AssignorMode = "Balanced" =>
        \A c1, c2 \in Clients : \A i1 \in mem_map[c1] : \A i2 \in mem_map[c2] :
            sub_map[c1][i1] = sub_map[c2][i2] =>
                LET cnt1 == Cardinality({ p \in AllPartitions : owner[p].c = c1 /\ owner[p].inc = i1 })
                    cnt2 == Cardinality({ p \in AllPartitions : owner[p].c = c2 /\ owner[p].inc = i2 })
                IN cnt1 <= cnt2 + 1 /\ cnt2 <= cnt1 + 1)

TargetFromOwner(owner) ==
    [c \in Clients |-> [inc \in Incarnations |->
        { p \in AllPartitions : owner[p].c = c /\ owner[p].inc = inc }]]

\* Deterministic slot order & round-robin Uniform assignor (do NOT combine with SYMMETRY SymmClients).
NumClients == Cardinality(Clients)
NumSlots   == NumClients * (MaxCrashes + 1)
ClientAt   == CHOOSE f \in [1..NumClients -> Clients] :
                  \A i, j \in 1..NumClients : i # j => f[i] # f[j]
SlotOfIdx(k) == [c   |-> ClientAt[((k - 1) \div (MaxCrashes + 1)) + 1],
                 inc |-> (k - 1) % (MaxCrashes + 1)]

UniformOwnerMap(mem_map, sub_map, tp) ==
    [p \in AllPartitions |->
        LET t    == TopicOf(p)
            elig == { k \in 1..NumSlots :
                         LET s == SlotOfIdx(k)
                         IN s.inc \in mem_map[s.c] /\ t \in sub_map[s.c][s.inc] }
        IN IF ~PartitionExists(p, tp) \/ elig = {}
           THEN NoOwner
           ELSE LET r == (p - 1) % Cardinality(elig)
                    k == CHOOSE x \in elig : Cardinality({ j \in elig : j < x }) = r
                IN SlotOfIdx(k)]

\* CurrentAssignmentBuilder helpers (org.apache.kafka.coordinator.group.modern.consumer)

\* CurrentAssignmentBuilder.ownsRevokedPartitions(pendingRev)
OwnsRevoked(has_owned, owned, pending_rev) ==
    IF ~has_owned THEN TRUE ELSE (owned \intersect pending_rev) # {}

\* CurrentAssignmentBuilder.subscribedTopicIds(): subscribed topics that currently exist in metadataImage
SubscribedExistingTopics(m, tp) ==
    { t \in Topics : t \in m.subscribed /\ tp[t] > 0 }

\* CurrentAssignmentBuilder.updateCurrentAssignment(memberEpoch, assignedPartitions)
UpdateCurrentAssignment(m, has_owned, owned, tp) ==
    LET sub_exist   == SubscribedExistingTopics(m, tp)
        removed     == { p \in AllPartitions : p \in m.assigned /\ TopicOf(p) \notin sub_exist }
        new_assign  == m.assigned \ removed
        new_pend    == m.pending_rev \union removed
    IN IF removed = {}
       THEN m
       ELSE IF new_pend # {} /\ OwnsRevoked(has_owned, owned, new_pend)
            THEN [m EXCEPT !.state        = "UnrevokedPartitions",
                           !.prev_epoch   = m.member_epoch,
                           !.member_epoch = m.member_epoch,
                           !.assigned     = new_assign,
                           !.pending_rev  = new_pend]
            ELSE [m EXCEPT !.prev_epoch   = m.member_epoch,
                           !.member_epoch = m.member_epoch,
                           !.assigned     = new_assign]

\* CurrentAssignmentBuilder.computeNextAssignment(memberEpoch, assignedPartitions)
ComputeNextAssignment(m, t_ep, t_assign, pe, has_owned, owned, tp) ==
    LET sub_exist     == SubscribedExistingTopics(m, tp)
        eff_target    == { p \in AllPartitions : p \in t_assign /\ TopicOf(p) \in sub_exist }
        keep_assign   == m.assigned \intersect eff_target
        pend_rev      == m.assigned \ keep_assign
        raw_pend_asgn == eff_target \ keep_assign
        \* Partition is unreleased iff owned in part_epoch by another member
        \* (not in this member's own partitionsPendingRevocation).
        unreleased    == { p \in AllPartitions :
                              p \in raw_pend_asgn /\ pe[p] # -1 /\ p \notin m.pending_rev }
        pend_asgn     == raw_pend_asgn \ unreleased
        has_unrel     == unreleased # {}
    IN CASE pend_rev # {} /\ OwnsRevoked(has_owned, owned, pend_rev) ->
                [m EXCEPT !.state        = "UnrevokedPartitions",
                          !.prev_epoch   = m.member_epoch,
                          !.member_epoch = m.member_epoch,
                          !.assigned     = keep_assign,
                          !.pending_rev  = pend_rev]
         [] pend_asgn # {} ->
                [m EXCEPT !.state        = IF has_unrel THEN "UnreleasedPartitions" ELSE "Stable",
                          !.prev_epoch   = m.member_epoch,
                          !.member_epoch = t_ep,
                          !.assigned     = keep_assign \union pend_asgn,
                          !.pending_rev  = {}]
         [] has_unrel ->
                [m EXCEPT !.state        = "UnreleasedPartitions",
                          !.prev_epoch   = m.member_epoch,
                          !.member_epoch = t_ep,
                          !.assigned     = keep_assign,
                          !.pending_rev  = {}]
         [] OTHER ->
                [m EXCEPT !.state        = "Stable",
                          !.prev_epoch   = m.member_epoch,
                          !.member_epoch = t_ep,
                          !.assigned     = keep_assign,
                          !.pending_rev  = {}]

\* CurrentAssignmentBuilder.build() + GroupMetadataManager.maybeReconcile()
MaybeReconcileMember(m, t_ep, t_assign, pe, sub_changed, has_owned, owned, tp) ==
    IF ~sub_changed /\ m.state = "Stable" /\ m.member_epoch = t_ep
    THEN m
    ELSE CASE m.state = "Stable" ->
                IF m.member_epoch # t_ep
                THEN ComputeNextAssignment(m, t_ep, t_assign, pe, has_owned, owned, tp)
                ELSE IF sub_changed
                     THEN UpdateCurrentAssignment(m, has_owned, owned, tp)
                     ELSE m
           [] m.state = "UnrevokedPartitions" ->
                IF OwnsRevoked(has_owned, owned, m.pending_rev)
                THEN IF sub_changed
                     THEN UpdateCurrentAssignment(m, has_owned, owned, tp)
                     ELSE m
                ELSE ComputeNextAssignment(m, t_ep, t_assign, pe, has_owned, owned, tp)
           [] m.state = "UnreleasedPartitions" ->
                ComputeNextAssignment(m, t_ep, t_assign, pe, has_owned, owned, tp)
           [] OTHER -> m

\* GroupMetadataManager.throwIfConsumerGroupMemberEpochIsInvalid()
IsValidMemberEpoch(m, req_epoch, has_owned, owned) ==
    \/ req_epoch = JOIN_GROUP_EPOCH
    \/ req_epoch = m.member_epoch
    \/ /\ req_epoch < m.member_epoch
       /\ req_epoch = m.prev_epoch
       /\ has_owned
       /\ owned \subseteq m.assigned

\* Client-side MemberState transition table (exact match to client MemberState.java)
TransitionClientState(prev, next) ==
    CASE prev = next -> next
      [] next = "Stable"         -> IF prev \in {"Joining", "Acknowledging", "Reconciling"} THEN next ELSE "IllegalState"
      [] next = "Reconciling"    -> IF prev \in {"Stable", "Joining", "Acknowledging", "Reconciling"} THEN next ELSE "IllegalState"
      [] next = "Acknowledging"  -> IF prev = "Reconciling" THEN next ELSE "IllegalState"
      [] next = "Fatal"          -> IF prev \in {"Joining", "Stable", "Reconciling", "Acknowledging",
                                                 "PrepareLeaving", "Leaving", "Unsubscribed"} THEN next ELSE "IllegalState"
      [] next = "Fenced"         -> IF prev \in {"Joining", "Stable", "Reconciling", "Acknowledging",
                                                 "PrepareLeaving", "Leaving"} THEN next ELSE "IllegalState"
      [] next = "Joining"        -> IF prev \in {"Fenced", "Unsubscribed", "Stale"} THEN next ELSE "IllegalState"
      [] next = "PrepareLeaving" -> IF prev \in {"Joining", "Stable", "Reconciling",
                                                 "Acknowledging", "Unsubscribed"} THEN next ELSE "IllegalState"
      [] next = "Leaving"        -> IF prev = "PrepareLeaving" THEN next ELSE "IllegalState"
      [] next = "Unsubscribed"   -> IF prev \in {"PrepareLeaving", "Leaving", "Fenced"} THEN next ELSE "IllegalState"
      [] next = "Stale"          -> IF prev = "Leaving" THEN next ELSE "IllegalState"
      [] OTHER                   -> "IllegalState"

CanHandleNewAssignment(st) ==
    st \in {"Stable", "Joining", "Acknowledging", "Reconciling"}

IsNotInGroup(st) ==
    st \in {"Unsubscribed", "Fenced", "Fatal", "Stale"}

\* Derived heartbeat-in-flight indicator (1-slot response buffers)
HasInflight(c) ==
    hb_res[c] # Nil \/ leave_res[c] # "None"

\* AbstractMembershipManager.targetAssignmentReconciled()
TargetAssignmentReconciled(c) ==
    \/ client_meta[c].target_sync = "None"
    \/ /\ client_meta[c].target_sync = "Synced"
       /\ client_assigned[c] = client_target[c]

\* ConsumerHeartbeatRequestManager.HeartbeatState: local.equals(sentFields.localAssignment)
SentMatchesCurr(c) ==
    /\ ~client_sent_fields[c].is_reset
    /\ client_sent_fields[c].ack_synced
    /\ client_sent_fields[c].owned = client_assigned[c]

\* AbstractMembershipManager.findResolvableAssignmentAndTriggerMetadataUpdate():
\* Topics present in client metadata cache or currently assigned (assignedTopicNamesCache).
ResolvableAssignment(c) ==
    LET known == client_meta[c].known_topics \union TopicsOf(client_assigned[c])
    IN { p \in AllPartitions : p \in client_target[c] /\ TopicOf(p) \in known }

\* Coordinator helper: removes member (c, inc) from group (consumerGroupFenceMembers).
FenceMember(c, inc) ==
    LET old_m    == coord_member[c][inc]
        new_cm   == [coord_member EXCEPT ![c][inc] = NoCoordMember]
        new_ta   == [target_assign EXCEPT ![c][inc] = {}]
        new_gep  == group_epoch + 1
        empty    == ~HasActiveMembers(new_cm)
        new_tep  == IF empty THEN new_gep ELSE target_epoch
        new_meta == MetaSnapshotFor(new_cm, broker_topic_parts)
    IN /\ coord_member'      = new_cm
       /\ target_assign'     = new_ta
       /\ group_epoch'       = new_gep
       /\ target_epoch'      = new_tep
       /\ coord_topic_parts' = new_meta
       /\ group_status'      = ComputeGroupStatus(new_cm, new_gep, new_tep)
       /\ part_epoch'        = UpdatePartEpochs(part_epoch, old_m, NoCoordMember)
       /\ offload_task'      = IF empty \/ (offload_task.active /\ offload_task.epoch >= new_gep)
                               THEN NoOffloadTask
                               ELSE offload_task
       /\ UNCHANGED <<group_exists, metadata_refresh_needed, coord_illegal>>

\* Convergence predicate (used for liveness property GroupStabilizes)
Converged ==
    /\ ~offload_task.active
    /\ ~coord_illegal
    /\ \A c \in Clients : \A inc \in Incarnations :
           coord_member[c][inc].active =>
               /\ inc = client_meta[c].inc
               /\ client_state[c] = "Stable"
    /\ \A c \in Clients :
           LET cm == client_meta[c]
           IN /\ ~HasInflight(c)
              /\ ~client_recon[c].active
              /\ ~cm.leave_in_prog
              /\ cm.pending_cb = "None"
              /\ \/ /\ client_state[c] = "Unsubscribed"
                    /\ ~coord_member[c][cm.inc].active
                    /\ client_assigned[c] = {}
                 \/ /\ client_state[c] = "Stable"
                    /\ group_exists
                    /\ client_epoch[c] = group_epoch
                    /\ coord_member[c][cm.inc].active
                    /\ coord_member[c][cm.inc].state = "Stable"
                    /\ coord_member[c][cm.inc].member_epoch = group_epoch
                    /\ coord_member[c][cm.inc].subscribed = cm.subscribed
                    /\ coord_member[c][cm.inc].assigned = client_assigned[c]
                    /\ target_assign[c][cm.inc] = client_assigned[c]
                    /\ TargetAssignmentReconciled(c)
                    /\ SentMatchesCurr(c)
    /\ IF ~HasActiveMembers(coord_member)
       THEN group_status = "Empty"
       ELSE /\ group_exists
            /\ group_status = "Stable"
            /\ group_epoch = target_epoch
            /\ ~metadata_refresh_needed

\* NOT PART OF THE PROTOCOL (stones-vs-ripples finiteness & no-op pruning):
\* A live client sends a regular heartbeat only when either the client or the
\* coordinator has pending protocol work (in real Kafka, Stable members also
\* send periodic keepalive heartbeats on heartbeat.interval.ms).
NeedsHeartbeat(c) ==
    LET cm == client_meta[c]
        m  == coord_member[c][cm.inc]
        hs == client_sent_fields[c]
    IN \/ client_state[c] \in {"Joining", "Acknowledging"}
       \/ hs.is_reset
       \/ cm.subscribed # hs.subscribed
       \/ ~SentMatchesCurr(c)
       \/ ~group_exists
       \/ ~m.active
       \/ m.member_epoch # client_epoch[c]
       \/ m.state # "Stable"
       \/ m.member_epoch # target_epoch
       \/ group_epoch > target_epoch
       \/ metadata_refresh_needed
       \/ m.assigned # client_target[c]
       \/ cm.target_sync = "None"

\* ****************************************************
\* ACTIONS: STONES (Unfair, Budgeted Perturbations)
\* ****************************************************

(*-----------------------------------------------------------
  ACTION: ChangeSubscription (Stone)

    Application calls consumer.subscribe(new_sub) while the
    client is actively in the group. Updates c_sub[c]; the
    next heartbeat includes subscribedTopicNames because it
    differs from c_sent_sub[c].
-----------------------------------------------------------*)

ChangeSubscription(c, new_sub) ==
    /\ perturb_ctr < MaxPerturbations
    /\ client_state[c] \in {"Joining", "Stable", "Reconciling", "Acknowledging"}
    /\ new_sub # {}
    /\ new_sub # client_meta[c].subscribed
    /\ client_meta' = [client_meta EXCEPT ![c] = [@ EXCEPT !.subscribed = new_sub]]
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_state, client_epoch,
                   client_assigned, client_target, client_recon, clientNetVars>>

(*-----------------------------------------------------------
  ACTION: StartLeaveGroup (Stone)

    Application calls consumer.unsubscribe() (leaveGroup(true)).
    - If Fenced: clears assignment and transitions Fenced -> Unsubscribed.
    - If active in group: transitions to PrepareLeaving and enqueues
      async leave revocation callback (pending_cb = "Leave").
-----------------------------------------------------------*)

StartLeaveGroup(c) ==
    /\ perturb_ctr < MaxPerturbations
    /\ client_state[c] \in {"Joining", "Stable", "Reconciling", "Acknowledging", "Fenced"}
    /\ IF client_state[c] = "Fenced"
       THEN /\ client_state'    = [client_state EXCEPT ![c] = TransitionClientState(@, "Unsubscribed")]
            /\ client_assigned' = [client_assigned EXCEPT ![c] = {}]
            /\ client_target'   = [client_target EXCEPT ![c] = {}]
            /\ client_meta'     = [client_meta EXCEPT ![c] = [@ EXCEPT !.subscribed  = {},
                                                                       !.target_sync = "None"]]
            /\ client_sent_fields'         = [client_sent_fields EXCEPT ![c] = [@ EXCEPT !.ack_synced = FALSE]]
       ELSE /\ client_state'    = [client_state EXCEPT ![c] = TransitionClientState(@, "PrepareLeaving")]
            /\ client_meta'     = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog = TRUE,
                                                                       !.pending_cb    = "Leave"]]
            /\ UNCHANGED <<client_assigned, client_target, client_sent_fields>>
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_epoch, client_recon, hb_res, leave_res>>

(*-----------------------------------------------------------
  ACTION: Resubscribe (Stone)

    An unsubscribed consumer that has finished leaving subscribes
    again and enters Joining via onConsumerPoll(), preserving its
    KIP-1082 member ID (client_meta[c].inc unchanged).
-----------------------------------------------------------*)

Resubscribe(c, new_sub) ==
    /\ perturb_ctr < MaxPerturbations
    /\ client_state[c] = "Unsubscribed"
    /\ ~client_meta[c].leave_in_prog
    /\ client_meta[c].pending_cb = "None"
    /\ ~HasInflight(c)
    /\ new_sub # {}
    /\ client_state'  = [client_state EXCEPT ![c] = TransitionClientState(@, "Joining")]
    /\ client_epoch'  = [client_epoch EXCEPT ![c] = JOIN_GROUP_EPOCH]
    /\ client_target' = [client_target EXCEPT ![c] = {}]
    /\ client_meta'   = [client_meta EXCEPT ![c] = [@ EXCEPT !.subscribed  = new_sub,
                                                             !.target_sync = "None"]]
    /\ client_recon'  = [client_recon EXCEPT ![c] =
                            IF @.active THEN [@ EXCEPT !.rejoined = TRUE] ELSE @]
    /\ perturb_ctr'   = perturb_ctr + 1
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_assigned, clientNetVars>>

(*-----------------------------------------------------------
  ACTION: PollTimerExpired (Stone)

    AbstractHeartbeatRequestManager.poll() detects expired
    max.poll.interval.ms while not already leaving:
    - transitions -> PrepareLeaving -> Leaving (epoch -1, curr NONE)
    - sends fire-and-forget leave heartbeat (response ignored)
    - transitions Leaving -> Stale (enqueues onPartitionsLost)
    - resets heartbeatRequestState and SentFields.
-----------------------------------------------------------*)

PollTimerExpired(c) ==
    /\ perturb_ctr < MaxPerturbations
    /\ client_state[c] \in {"Joining", "Stable", "Reconciling", "Acknowledging"}
    /\ LET st1      == TransitionClientState(client_state[c], "PrepareLeaving")
           st2      == TransitionClientState(st1, "Leaving")
           st3      == TransitionClientState(st2, "Stale")
           inc      == client_meta[c].inc
           new_sync == IF client_meta[c].target_sync = "None" THEN "None" ELSE "Unreconciled"
       IN /\ client_state'    = [client_state EXCEPT ![c] = st3]
          /\ client_epoch'    = [client_epoch EXCEPT ![c] = LEAVE_GROUP_EPOCH]
          /\ client_assigned' = [client_assigned EXCEPT ![c] = {}]
          /\ client_meta'     = [client_meta EXCEPT ![c] = [@ EXCEPT !.target_sync = new_sync,
                                                                     !.pending_cb  = "Stale"]]
          /\ client_sent_fields'         = [client_sent_fields EXCEPT ![c] = SentFieldsReset]
          /\ IF group_exists /\ coord_member[c][inc].active
             THEN FenceMember(c, inc)
             ELSE UNCHANGED coordVars
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<broker_topic_parts, client_target, client_recon, hb_res, leave_res>>

(*-----------------------------------------------------------
  ACTION: ClientCrash (Stone)

    Consumer process crashes and restarts with a fresh KIP-1082
    member ID (inc + 1), empty local state, and a fresh TCP
    connection (discarding in-flight responses). The old member
    incarnation stays active on the coordinator until expired
    by DeadMemberExpired.
-----------------------------------------------------------*)

ClientCrash(c) ==
    /\ perturb_ctr < MaxPerturbations
    /\ client_meta[c].inc < MaxCrashes
    /\ client_state[c] # "Unsubscribed"
    /\ client_state'    = [client_state EXCEPT ![c] = "Joining"]
    /\ client_epoch'    = [client_epoch EXCEPT ![c] = JOIN_GROUP_EPOCH]
    /\ client_assigned' = [client_assigned EXCEPT ![c] = {}]
    /\ client_target'   = [client_target EXCEPT ![c] = {}]
    /\ client_meta'     = [client_meta EXCEPT ![c] = [
                              inc           |-> @.inc + 1,
                              subscribed    |-> IF @.subscribed = {} THEN Topics ELSE @.subscribed,
                              known_topics  |-> { t \in Topics : broker_topic_parts[t] > 0 },
                              target_sync   |-> "None",
                              pending_cb    |-> "None",
                              leave_in_prog |-> FALSE]]
    /\ client_recon'    = [client_recon EXCEPT ![c] = NoRecon]
    /\ client_sent_fields'         = [client_sent_fields EXCEPT ![c] = SentFieldsReset]
    /\ hb_res'          = [hb_res EXCEPT ![c] = Nil]
    /\ leave_res'       = [leave_res EXCEPT ![c] = "None"]
    /\ perturb_ctr'     = perturb_ctr + 1
    /\ UNCHANGED <<broker_topic_parts, coordVars>>

(*-----------------------------------------------------------
  ACTION: LiveMemberExpired (Stone)

    Coordinator session timeout or rebalance timeout fires for
    the client's current active incarnation, fencing and
    removing it from the group without notifying the client
    (the client discovers this on its next heartbeat).
-----------------------------------------------------------*)

LiveMemberExpired(c) ==
    /\ perturb_ctr < MaxPerturbations
    /\ group_exists
    /\ coord_member[c][client_meta[c].inc].active
    /\ FenceMember(c, client_meta[c].inc)
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<broker_topic_parts, clientMemVars, clientNetVars>>

(*-----------------------------------------------------------
  ACTION: DropHeartbeatRequest (Stone)

    Client sends a regular or leave heartbeat (running
    onHeartbeatRequestGenerated), but the request is lost on
    the wire before reaching the coordinator. Client handles
    RetriableException: resets SentFields and calls
    onHeartbeatFailure(true).
-----------------------------------------------------------*)

DropHeartbeatRequest(c) ==
    /\ perturb_ctr < MaxPerturbations
    /\ \/ /\ client_state[c] \in {"Joining", "Reconciling", "Acknowledging", "Stable", "PrepareLeaving"}
          /\ ~HasInflight(c)
          /\ NeedsHeartbeat(c)
          /\ LET next_st ==
                    IF client_state[c] = "Acknowledging"
                    THEN IF TargetAssignmentReconciled(c)
                         THEN TransitionClientState(client_state[c], "Stable")
                         ELSE TransitionClientState(client_state[c], "Reconciling")
                    ELSE client_state[c]
             IN client_state' = [client_state EXCEPT ![c] = next_st]
          /\ UNCHANGED client_meta
       \/ /\ client_state[c] = "Leaving"
          /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Unsubscribed")]
          /\ client_meta'  = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog = FALSE]]
    /\ client_sent_fields' = [client_sent_fields EXCEPT ![c] = SentFieldsReset]
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_epoch, client_assigned,
                   client_target, client_recon, hb_res, leave_res>>

(*-----------------------------------------------------------
  ACTION: DropHeartbeatResponse (Stone)

    An in-flight response (regular or leave) is lost on the
    wire AFTER the coordinator has already processed the request.
    Client handles RetriableException: clears requestInFlight,
    resets SentFields, and calls onHeartbeatFailure(true).
    Exercises KIP-848 previousMemberEpoch recovery.
-----------------------------------------------------------*)

DropHeartbeatResponse(c) ==
    /\ perturb_ctr < MaxPerturbations
    /\ \/ /\ hb_res[c] # Nil
          /\ hb_res'      = [hb_res EXCEPT ![c] = Nil]
          /\ client_meta' = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog =
                                IF client_state[c] = "Unsubscribed" THEN FALSE ELSE @]]
          /\ UNCHANGED leave_res
       \/ /\ hb_res[c] = Nil
          /\ leave_res[c] # "None"
          /\ leave_res'   = [leave_res EXCEPT ![c] = "None"]
          /\ client_meta' = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog =
                                IF client_state[c] = "Unsubscribed" THEN FALSE ELSE @]]
          /\ UNCHANGED hb_res
    /\ client_sent_fields' = [client_sent_fields EXCEPT ![c] = SentFieldsReset]
    /\ perturb_ctr' = perturb_ctr + 1
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_state, client_epoch,
                   client_assigned, client_target, client_recon>>

(*-----------------------------------------------------------
  ACTIONS: CreateTopic, AddPartition, DeleteTopic (Stones)

    Cluster metadata changes (GroupMetadataManager.onMetadataUpdate).
    Updates broker_topic_parts[t] and sets metadata_refresh_needed
    if any active group member subscribes to t. Does NOT immediately
    push the new topic to client metadata caches, modeling real
    client metadata lag and partial-resolution reconciliation.
-----------------------------------------------------------*)

ApplyMetadataChange(t, new_cnt) ==
    LET subscribed_now == t \in GroupSubscribedTopics(coord_member)
    IN /\ broker_topic_parts'      = [broker_topic_parts EXCEPT ![t] = new_cnt]
       /\ metadata_refresh_needed' = IF subscribed_now THEN TRUE ELSE metadata_refresh_needed
       /\ perturb_ctr'             = perturb_ctr + 1
       /\ UNCHANGED <<group_exists, group_epoch, group_status, target_epoch, target_assign,
                      coord_member, part_epoch, coord_topic_parts, offload_task, coord_illegal,
                      clientMemVars, clientNetVars>>

CreateTopic(t) ==
    /\ AllowMetadataChanges
    /\ perturb_ctr < MaxPerturbations
    /\ broker_topic_parts[t] = 0
    /\ ApplyMetadataChange(t, 1)

AddPartition(t) ==
    /\ AllowMetadataChanges
    /\ perturb_ctr < MaxPerturbations
    /\ broker_topic_parts[t] > 0
    /\ broker_topic_parts[t] < MaxPartitionsPerTopic
    /\ ApplyMetadataChange(t, broker_topic_parts[t] + 1)

DeleteTopic(t) ==
    /\ AllowMetadataChanges
    /\ perturb_ctr < MaxPerturbations
    /\ broker_topic_parts[t] > 0
    /\ ApplyMetadataChange(t, 0)

\* ****************************************************
\* ACTIONS: RIPPLES (Fair, Unbudgeted Protocol Progress)
\* ****************************************************

\* Client-reported owned partitions in ConsumerGroupHeartbeatRequest.topicPartitions.
\* Apache Kafka trunk (ConsumerHeartbeatRequestManager.java:308-314) reports only
\* currentAssignment (client_assigned[c]), omitting partitions already received in
\* currentTargetAssignment or actively being reconciled (Issue #1).
ClientReportedOwned(c) ==
    IF FixOwnedPartitionsReport
    THEN client_assigned[c] \union client_target[c]
         \union (IF client_recon[c].active /\ ~client_recon[c].rejoined
                 THEN client_recon[c].partitions ELSE {})
    ELSE client_assigned[c]

(*-----------------------------------------------------------
  ACTIONS: CallHeartbeat / CallHeartbeatInlineAssign
           (Ripples — Step 1 of Regular Heartbeat RPC)

    Client c builds ConsumerGroupHeartbeatRequest via HeartbeatState,
    runs onHeartbeatRequestGenerated(), and the coordinator executes
    GroupMetadataManager.consumerGroupHeartbeat(), writing the response
    into hb_res[c].
    - CallHeartbeat handles error responses, already-assigned epochs,
      and async offloaded assignment scheduling (OffloadAssignor = TRUE).
    - CallHeartbeatInlineAssign handles the synchronous inline target
      assignment path when OffloadAssignor = FALSE and new_gep > target_epoch.
-----------------------------------------------------------*)

\* Shared post-assignment coordinator update and response write
FinishHeartbeatAccept(c, inc, old_m, base_m, upd_m0, req_epoch, is_full_req,
                      sub_changed, send_tp, req_owned, new_gep, new_c_tp, new_m_ref) ==
    LET upd_m1    == MaybeReconcileMember(
                         upd_m0, target_epoch', target_assign'[c][inc],
                         part_epoch, sub_changed, send_tp,
                         req_owned, broker_topic_parts)
        new_cm    == [coord_member EXCEPT ![c][inc] = upd_m1]
        send_asgn == req_epoch = JOIN_GROUP_EPOCH
                     \/ is_full_req
                     \/ upd_m1.assigned # base_m.assigned
        pe_rem    == PartEpochAfterRemove(part_epoch, old_m)
    IN /\ group_exists'            = TRUE
       /\ group_epoch'             = new_gep
       /\ coord_member'            = new_cm
       /\ group_status'            = ComputeGroupStatus(new_cm, new_gep, target_epoch')
       /\ coord_illegal'           = (coord_illegal \/ AddPartEpochConflict(pe_rem, upd_m1))
       /\ part_epoch'              = UpdatePartEpochs(part_epoch, old_m, upd_m1)
       /\ coord_topic_parts'       = new_c_tp
       /\ metadata_refresh_needed' = new_m_ref
       /\ hb_res'                  = [hb_res EXCEPT ![c] = [
              error        |-> Nil,
              member_epoch |-> upd_m1.member_epoch,
              has_assign   |-> send_asgn,
              assignment   |-> IF send_asgn THEN upd_m1.assigned ELSE {}]]

CallHeartbeat(c) ==
    /\ client_state[c] \in {"Joining", "Reconciling", "Acknowledging", "Stable", "PrepareLeaving"}
    \* NOT PART OF THE PROTOCOL (1-slot response buffer): wait for any in-flight response
    \* to arrive or drop before sending the next regular heartbeat.
    /\ ~HasInflight(c)
    /\ NeedsHeartbeat(c)
    /\ LET cm           == client_meta[c]
           hs           == client_sent_fields[c]
           inc          == cm.inc
           req_epoch    == client_epoch[c]
           send_all     == client_state[c] = "Joining"
           send_rebal   == send_all \/ hs.is_reset
           send_sub     == send_all \/ hs.is_reset \/ cm.subscribed # hs.subscribed
           send_tp      == send_all \/ ~SentMatchesCurr(c)
           req_sub      == cm.subscribed
           req_owned    == ClientReportedOwned(c)
           is_full_req  == send_rebal /\ send_sub /\ send_tp
           next_c_state ==
                IF client_state[c] = "Acknowledging"
                THEN IF TargetAssignmentReconciled(c)
                     THEN TransitionClientState(client_state[c], "Stable")
                     ELSE TransitionClientState(client_state[c], "Reconciling")
                ELSE client_state[c]
           create_if_missing == req_epoch = JOIN_GROUP_EPOCH
           grp_missing  == ~group_exists /\ ~create_if_missing
           old_m        == coord_member[c][inc]
           mem_unknown  == ~grp_missing /\ ~old_m.active /\ ~create_if_missing
           epoch_bad    == ~grp_missing /\ ~mem_unknown /\ old_m.active /\
                           ~IsValidMemberEpoch(old_m, req_epoch, send_tp, req_owned)
       IN /\ client_state' = [client_state EXCEPT ![c] = next_c_state]
          /\ client_sent_fields' = [client_sent_fields EXCEPT ![c] = [
                                 is_reset   |-> FALSE,
                                 subscribed |-> IF send_sub THEN req_sub ELSE @.subscribed,
                                 owned      |-> IF send_tp THEN req_owned ELSE @.owned,
                                 ack_synced |-> IF send_tp THEN TRUE ELSE @.ack_synced]]
          /\ CASE grp_missing ->
                    /\ hb_res' = [hb_res EXCEPT ![c] = [
                           error        |-> "GroupIdNotFound",
                           member_epoch |-> 0,
                           has_assign   |-> FALSE,
                           assignment   |-> {}]]
                    /\ UNCHANGED coordVars
               [] mem_unknown ->
                    /\ hb_res' = [hb_res EXCEPT ![c] = [
                           error        |-> "UnknownMemberId",
                           member_epoch |-> 0,
                           has_assign   |-> FALSE,
                           assignment   |-> {}]]
                    /\ UNCHANGED coordVars
               [] epoch_bad ->
                    \* Real Kafka throws FencedMemberEpochException WITHOUT removing the member!
                    /\ hb_res' = [hb_res EXCEPT ![c] = [
                           error        |-> "FencedMemberEpoch",
                           member_epoch |-> 0,
                           has_assign   |-> FALSE,
                           assignment   |-> {}]]
                    /\ UNCHANGED coordVars
               [] OTHER ->
                    LET base_m == IF old_m.active
                                  THEN old_m
                                  ELSE [NoCoordMember EXCEPT !.active = TRUE]
                        upd_m0 == IF send_sub
                                  THEN [base_m EXCEPT !.subscribed = req_sub]
                                  ELSE base_m
                        sub_changed == upd_m0.subscribed # base_m.subscribed
                        cm_sub      == [coord_member EXCEPT ![c][inc] = upd_m0]
                        new_meta    == MetaSnapshotFor(cm_sub, broker_topic_parts)
                        do_meta_chk == sub_changed \/ metadata_refresh_needed
                        meta_diff   == do_meta_chk /\ (new_meta # coord_topic_parts)
                        bump_gep    == sub_changed \/ meta_diff
                        new_gep     == IF bump_gep THEN group_epoch + 1 ELSE group_epoch
                        new_c_tp    == IF bump_gep THEN new_meta ELSE coord_topic_parts
                        new_m_ref   == IF do_meta_chk THEN FALSE ELSE metadata_refresh_needed
                        need_assign == new_gep > target_epoch /\ ~offload_task.active
                        cancel_off  == offload_task.active /\ bump_gep /\ offload_task.epoch >= new_gep
                    IN /\ (OffloadAssignor \/ ~need_assign)
                       /\ target_epoch'  = target_epoch
                       /\ target_assign' = target_assign
                       /\ offload_task'  =
                            IF need_assign
                            THEN [active      |-> TRUE,
                                  epoch       |-> new_gep,
                                  members     |-> ActiveSlotMap(cm_sub),
                                  subscribed  |-> SubscribedMap(cm_sub),
                                  topic_parts |-> broker_topic_parts]
                            ELSE IF cancel_off THEN NoOffloadTask ELSE offload_task
                       /\ FinishHeartbeatAccept(c, inc, old_m, base_m, upd_m0, req_epoch,
                                                is_full_req, sub_changed, send_tp, req_owned,
                                                new_gep, new_c_tp, new_m_ref)
    /\ UNCHANGED <<broker_topic_parts, client_epoch, client_assigned, client_target,
                   client_meta, client_recon, leave_res, perturb_ctr>>

CallHeartbeatInlineAssign(c) ==
    /\ ~OffloadAssignor
    /\ client_state[c] \in {"Joining", "Reconciling", "Acknowledging", "Stable", "PrepareLeaving"}
    \* NOT PART OF THE PROTOCOL (1-slot response buffer): see CallHeartbeat.
    /\ ~HasInflight(c)
    /\ NeedsHeartbeat(c)
    /\ LET cm           == client_meta[c]
           hs           == client_sent_fields[c]
           inc          == cm.inc
           req_epoch    == client_epoch[c]
           send_all     == client_state[c] = "Joining"
           send_rebal   == send_all \/ hs.is_reset
           send_sub     == send_all \/ hs.is_reset \/ cm.subscribed # hs.subscribed
           send_tp      == send_all \/ ~SentMatchesCurr(c)
           req_sub      == cm.subscribed
           req_owned    == ClientReportedOwned(c)
           is_full_req  == send_rebal /\ send_sub /\ send_tp
           next_c_state ==
                IF client_state[c] = "Acknowledging"
                THEN IF TargetAssignmentReconciled(c)
                     THEN TransitionClientState(client_state[c], "Stable")
                     ELSE TransitionClientState(client_state[c], "Reconciling")
                ELSE client_state[c]
           create_if_missing == req_epoch = JOIN_GROUP_EPOCH
           old_m        == coord_member[c][inc]
           base_m       == IF old_m.active THEN old_m ELSE [NoCoordMember EXCEPT !.active = TRUE]
           upd_m0       == IF send_sub THEN [base_m EXCEPT !.subscribed = req_sub] ELSE base_m
           sub_changed  == upd_m0.subscribed # base_m.subscribed
           cm_sub       == [coord_member EXCEPT ![c][inc] = upd_m0]
           am_sub       == ActiveSlotMap(cm_sub)
           sm_sub       == SubscribedMap(cm_sub)
           new_meta     == MetaSnapshotFor(cm_sub, broker_topic_parts)
           do_meta_chk  == sub_changed \/ metadata_refresh_needed
           meta_diff    == do_meta_chk /\ (new_meta # coord_topic_parts)
           bump_gep     == sub_changed \/ meta_diff
           new_gep      == IF bump_gep THEN group_epoch + 1 ELSE group_epoch
           new_c_tp     == IF bump_gep THEN new_meta ELSE coord_topic_parts
           new_m_ref    == IF do_meta_chk THEN FALSE ELSE metadata_refresh_needed
       IN /\ (group_exists \/ create_if_missing)
          /\ (old_m.active \/ create_if_missing)
          /\ (old_m.active => IsValidMemberEpoch(old_m, req_epoch, send_tp, req_owned))
          /\ new_gep > target_epoch
          /\ ~offload_task.active
          /\ client_state' = [client_state EXCEPT ![c] = next_c_state]
          /\ client_sent_fields' = [client_sent_fields EXCEPT ![c] = [
                                 is_reset   |-> FALSE,
                                 subscribed |-> IF send_sub THEN req_sub ELSE @.subscribed,
                                 owned      |-> IF send_tp THEN req_owned ELSE @.owned,
                                 ack_synced |-> IF send_tp THEN TRUE ELSE @.ack_synced]]
          /\ IF AssignorMode = "Uniform"
             THEN /\ target_epoch'  = new_gep
                  /\ target_assign' = TargetFromOwner(UniformOwnerMap(am_sub, sm_sub, broker_topic_parts))
                  /\ offload_task'  = NoOffloadTask
                  /\ FinishHeartbeatAccept(c, inc, old_m, base_m, upd_m0, req_epoch,
                                           is_full_req, sub_changed, send_tp, req_owned,
                                           new_gep, new_c_tp, new_m_ref)
             ELSE \E owner \in [AllPartitions -> ValidOwnerSlots] :
                      /\ IsValidOwnerMap(owner, am_sub, sm_sub, broker_topic_parts)
                      /\ target_epoch'  = new_gep
                      /\ target_assign' = TargetFromOwner(owner)
                      /\ offload_task'  = NoOffloadTask
                      /\ FinishHeartbeatAccept(c, inc, old_m, base_m, upd_m0, req_epoch,
                                               is_full_req, sub_changed, send_tp, req_owned,
                                               new_gep, new_c_tp, new_m_ref)
    /\ UNCHANGED <<broker_topic_parts, client_epoch, client_assigned, client_target,
                   client_meta, client_recon, leave_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: CallLeaveHeartbeat (Ripple — Step 1 of Leave Heartbeat RPC)

    Client in Leaving sends ConsumerGroupHeartbeatRequest with
    memberEpoch = -1 (even if a previous regular heartbeat is
    still in flight, matching shouldSendLeaveHeartbeatNow()),
    transitions Leaving -> Unsubscribed, and coordinator executes
    GroupMetadataManager.consumerGroupLeave().
-----------------------------------------------------------*)

CallLeaveHeartbeat(c) ==
    /\ client_state[c] = "Leaving"
    /\ LET inc == client_meta[c].inc
       IN /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Unsubscribed")]
          /\ client_sent_fields' = [client_sent_fields EXCEPT ![c] = [
                                 is_reset   |-> FALSE,
                                 subscribed |-> {},
                                 owned      |-> {},
                                 ack_synced |-> TRUE]]
          /\ CASE ~group_exists ->
                    /\ leave_res' = [leave_res EXCEPT ![c] = "GroupIdNotFound"]
                    /\ UNCHANGED coordVars
               [] ~coord_member[c][inc].active ->
                    /\ leave_res' = [leave_res EXCEPT ![c] = "UnknownMemberId"]
                    /\ UNCHANGED coordVars
               [] OTHER ->
                    /\ FenceMember(c, inc)
                    /\ leave_res' = [leave_res EXCEPT ![c] = "Ok"]
    /\ UNCHANGED <<broker_topic_parts, client_epoch, client_assigned, client_target,
                   client_meta, client_recon, hb_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: HandleHeartbeatResponse (Ripple — Step 2 of Regular Heartbeat RPC)

    Client consumes hb_res[c], executing AbstractHeartbeatRequestManager.onResponse()
    and AbstractMembershipManager.onHeartbeatSuccess() / transitionToFenced().
-----------------------------------------------------------*)

HandleHeartbeatResponse(c) ==
    /\ hb_res[c] # Nil
    /\ LET res == hb_res[c]
           st  == client_state[c]
           cm  == client_meta[c]
       IN /\ hb_res' = [hb_res EXCEPT ![c] = Nil]
          /\ IF res.error = Nil
             THEN \* onHeartbeatSuccess(response)
                  /\ IF st = "Leaving" \/ IsNotInGroup(st)
                     THEN UNCHANGED clientMemVars
                     ELSE /\ client_epoch' = [client_epoch EXCEPT ![c] = res.member_epoch]
                          /\ IF res.has_assign /\ CanHandleNewAssignment(st)
                             THEN \* processAssignmentReceived(res.assignment)
                                  LET target_changes == cm.target_sync = "None" \/ res.assignment # client_target[c]
                                      curr_valid     == cm.target_sync \in {"Outdated", "Synced"}
                                      new_target     == IF target_changes THEN res.assignment ELSE client_target[c]
                                      new_sync       == IF target_changes
                                                        THEN IF curr_valid THEN "Outdated" ELSE "Unreconciled"
                                                        ELSE cm.target_sync
                                      reconciled     == new_sync = "Synced" /\ client_assigned[c] = new_target
                                      next_st        == IF ~reconciled
                                                        THEN TransitionClientState(st, "Reconciling")
                                                        ELSE IF st \in {"Reconciling", "Joining"}
                                                             THEN TransitionClientState(st, "Stable")
                                                             ELSE st
                                  IN /\ client_state'  = [client_state EXCEPT ![c] = next_st]
                                     /\ client_target' = [client_target EXCEPT ![c] = new_target]
                                     /\ client_meta'   = [client_meta EXCEPT ![c] = [@ EXCEPT !.target_sync = new_sync]]
                                     /\ client_recon'  = [client_recon EXCEPT ![c] =
                                                             IF @.active /\ target_changes
                                                             THEN [@ EXCEPT !.stale = TRUE]
                                                             ELSE @]
                             ELSE UNCHANGED <<client_state, client_target, client_meta, client_recon>>
                          /\ UNCHANGED client_assigned
                  /\ UNCHANGED client_sent_fields
             ELSE \* onErrorResponse(response): always resets SentFields
                  /\ client_sent_fields' = [client_sent_fields EXCEPT ![c] = SentFieldsReset]
                  /\ CASE res.error = "GroupIdNotFound" ->
                            IF st = "Unsubscribed"
                            THEN /\ client_meta' = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog = FALSE]]
                                 /\ UNCHANGED <<client_state, client_epoch, client_assigned,
                                                client_target, client_recon>>
                            ELSE /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Fatal")]
                                 /\ UNCHANGED <<client_epoch, client_assigned, client_target,
                                                client_meta, client_recon>>
                       [] res.error \in {"FencedMemberEpoch", "UnknownMemberId"} ->
                            \* transitionToFenced() + onHeartbeatFailure(false)
                            CASE st = "PrepareLeaving" ->
                                    LET st1      == TransitionClientState(st, "Leaving")
                                        st2      == TransitionClientState(st1, "Unsubscribed")
                                        new_sync == IF cm.target_sync = "None" THEN "None" ELSE "Unreconciled"
                                    IN /\ client_state'    = [client_state EXCEPT ![c] = st2]
                                       /\ client_epoch'    = [client_epoch EXCEPT ![c] = LEAVE_GROUP_EPOCH]
                                       /\ client_assigned' = [client_assigned EXCEPT ![c] = {}]
                                       /\ client_meta'     = [client_meta EXCEPT ![c] = [@ EXCEPT !.target_sync   = new_sync,
                                                                                                  !.leave_in_prog = FALSE]]
                                       /\ UNCHANGED <<client_target, client_recon>>
                              [] st = "Leaving" ->
                                    /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Unsubscribed")]
                                    /\ client_meta'  = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog = FALSE]]
                                    /\ UNCHANGED <<client_epoch, client_assigned, client_target, client_recon>>
                              [] st = "Unsubscribed" ->
                                    /\ client_meta' = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog = FALSE]]
                                    /\ UNCHANGED <<client_state, client_epoch, client_assigned,
                                                   client_target, client_recon>>
                              [] st = "Fenced" ->
                                    \* AbstractMembershipManager.transitionTo(FENCED) is a self-transition
                                    /\ client_epoch' = [client_epoch EXCEPT ![c] = JOIN_GROUP_EPOCH]
                                    /\ client_meta'  = [client_meta EXCEPT ![c] = [@ EXCEPT !.pending_cb = "Fenced"]]
                                    /\ UNCHANGED <<client_state, client_assigned, client_target, client_recon>>
                              [] FixStaleFencedTransition /\ st \in {"Stale", "Fatal"} ->
                                    UNCHANGED clientMemVars
                              [] OTHER ->
                                    \* When FixStaleFencedTransition = FALSE and st = "Stale", Apache Kafka
                                    \* trunk calls transitionTo(FENCED) from STALE, throwing IllegalStateException
                                    \* (Issue #2).
                                    /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Fenced")]
                                    /\ client_epoch' = [client_epoch EXCEPT ![c] = JOIN_GROUP_EPOCH]
                                    /\ client_meta'  = [client_meta EXCEPT ![c] = [@ EXCEPT !.pending_cb = "Fenced"]]
                                    /\ UNCHANGED <<client_assigned, client_target, client_recon>>
                       [] OTHER -> FALSE
    /\ UNCHANGED <<broker_topic_parts, coordVars, leave_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: HandleLeaveResponse (Ripple — Step 2 of Leave Heartbeat RPC)

    Client consumes leave_res[c] (FIFO after any earlier hb_res[c]
    on the same TCP connection). Completes leaveGroupInProgress on
    Ok or error while Unsubscribed.
-----------------------------------------------------------*)

HandleLeaveResponse(c) ==
    /\ hb_res[c] = Nil
    /\ leave_res[c] # "None"
    /\ LET res == leave_res[c]
           st  == client_state[c]
       IN /\ leave_res' = [leave_res EXCEPT ![c] = "None"]
          /\ IF res = "Ok"
             THEN /\ client_meta' = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog = FALSE]]
                  /\ UNCHANGED <<client_state, client_sent_fields>>
             ELSE /\ client_sent_fields' = [client_sent_fields EXCEPT ![c] = SentFieldsReset]
                  /\ IF res = "GroupIdNotFound" /\ st # "Unsubscribed"
                     THEN /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Fatal")]
                          /\ client_meta'  = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog = FALSE]]
                     ELSE /\ client_meta'  = [client_meta EXCEPT ![c] = [@ EXCEPT !.leave_in_prog =
                                                 IF st = "Unsubscribed" THEN FALSE ELSE @]]
                          /\ UNCHANGED client_state
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_epoch, client_assigned,
                   client_target, client_recon, hb_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: StartReconciliation (Ripple)

    AbstractMembershipManager.maybeReconcile():
    Resolves client_target[c] against client metadata + assigned cache.
    - Fast path (lines 898-908): if curr is non-NONE and resolved
      equals assigned with a newer localEpoch (target_sync = "Outdated"),
      syncs localEpoch and transitions immediately to Acknowledging.
    - Normal path: starts async revocation + assignment reconciliation
      for the resolved subset.
-----------------------------------------------------------*)

StartReconciliation(c) ==
    /\ client_state[c] = "Reconciling"
    /\ ~TargetAssignmentReconciled(c)
    /\ ~client_recon[c].active
    /\ LET resolved   == ResolvableAssignment(c)
           curr_valid == client_meta[c].target_sync \in {"Outdated", "Synced"}
       IN IF curr_valid /\ resolved = client_assigned[c]
          THEN /\ client_meta[c].target_sync = "Outdated"
               /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Acknowledging")]
               /\ client_meta'  = [client_meta EXCEPT ![c] = [@ EXCEPT !.target_sync = "Synced"]]
               /\ client_sent_fields'      = [client_sent_fields EXCEPT ![c] = [@ EXCEPT !.ack_synced = FALSE]]
               /\ UNCHANGED client_recon
          ELSE /\ client_recon' = [client_recon EXCEPT ![c] = [
                      active     |-> TRUE,
                      partitions |-> resolved,
                      stale      |-> FALSE,
                      rejoined   |-> FALSE]]
               /\ UNCHANGED <<client_state, client_meta, client_sent_fields>>
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_epoch, client_assigned,
                   client_target, hb_res, leave_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: CompleteReconciliation (Ripple)

    Ongoing async reconciliation (commit + onPartitionsRevoked +
    onPartitionsAssigned) finishes. Checks maybeAbortReconciliation():
    if still Reconciling and did not rejoin while running, applies
    the reconciled assignment and transitions to Acknowledging.
-----------------------------------------------------------*)

CompleteReconciliation(c) ==
    /\ client_recon[c].active
    /\ LET rec == client_recon[c]
       IN /\ client_recon' = [client_recon EXCEPT ![c] = NoRecon]
          /\ IF client_state[c] = "Reconciling" /\ ~rec.rejoined
             THEN /\ client_state'    = [client_state EXCEPT ![c] = TransitionClientState(@, "Acknowledging")]
                  /\ client_assigned' = [client_assigned EXCEPT ![c] = rec.partitions]
                  /\ client_meta'     = [client_meta EXCEPT ![c] = [@ EXCEPT !.target_sync =
                                            IF rec.stale THEN "Outdated" ELSE "Synced"]]
                  /\ client_sent_fields'         = [client_sent_fields EXCEPT ![c] = [@ EXCEPT !.ack_synced = FALSE]]
             ELSE UNCHANGED <<client_state, client_assigned, client_meta, client_sent_fields>>
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_epoch, client_target,
                   hb_res, leave_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: CompleteLeaveCallbacks (Ripple)

    Async leave callbacks complete (clearAssignmentAndLeaveGroup).
    Clears subscription and assignment, and if still PrepareLeaving
    sets epoch = -1 and transitions PrepareLeaving -> Leaving.
-----------------------------------------------------------*)

CompleteLeaveCallbacks(c) ==
    /\ client_meta[c].pending_cb = "Leave"
    /\ client_assigned' = [client_assigned EXCEPT ![c] = {}]
    /\ client_target'   = [client_target EXCEPT ![c] = {}]
    /\ client_meta'     = [client_meta EXCEPT ![c] = [@ EXCEPT !.pending_cb  = "None",
                                                               !.subscribed  = {},
                                                               !.target_sync = "None"]]
    /\ client_sent_fields'         = [client_sent_fields EXCEPT ![c] = [@ EXCEPT !.ack_synced = FALSE]]
    /\ IF client_state[c] = "PrepareLeaving"
       THEN /\ client_epoch' = [client_epoch EXCEPT ![c] = LEAVE_GROUP_EPOCH]
            /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Leaving")]
       ELSE UNCHANGED <<client_epoch, client_state>>
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_recon, hb_res, leave_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: CompleteFencedCallback (Ripple)

    Async onPartitionsLost callback after fencing completes:
    clears assignment and, if still Fenced, transitions to
    Joining (preserving KIP-1082 member ID and marking any
    in-flight reconciliation as rejoined).
-----------------------------------------------------------*)

CompleteFencedCallback(c) ==
    /\ client_meta[c].pending_cb = "Fenced"
    /\ client_assigned' = [client_assigned EXCEPT ![c] = {}]
    /\ client_target'   = [client_target EXCEPT ![c] = {}]
    /\ client_meta'     = [client_meta EXCEPT ![c] = [@ EXCEPT !.pending_cb  = "None",
                                                               !.target_sync = "None"]]
    /\ client_sent_fields'         = [client_sent_fields EXCEPT ![c] = [@ EXCEPT !.ack_synced = FALSE]]
    /\ IF client_state[c] = "Fenced"
       THEN /\ client_epoch' = [client_epoch EXCEPT ![c] = JOIN_GROUP_EPOCH]
            /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Joining")]
            /\ client_recon' = [client_recon EXCEPT ![c] =
                                  IF @.active THEN [@ EXCEPT !.rejoined = TRUE] ELSE @]
       ELSE UNCHANGED <<client_epoch, client_state, client_recon>>
    /\ UNCHANGED <<broker_topic_parts, coordVars, hb_res, leave_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: CompleteStaleRelease (Ripple)

    Async onPartitionsLost callback after poll timer expiry
    completes in Stale state, clearing the local assignment.
-----------------------------------------------------------*)

CompleteStaleRelease(c) ==
    /\ client_meta[c].pending_cb = "Stale"
    /\ client_assigned' = [client_assigned EXCEPT ![c] = {}]
    /\ client_target'   = [client_target EXCEPT ![c] = {}]
    /\ client_meta'     = [client_meta EXCEPT ![c] = [@ EXCEPT !.pending_cb  = "None",
                                                               !.target_sync = "None"]]
    /\ client_sent_fields'         = [client_sent_fields EXCEPT ![c] = [@ EXCEPT !.ack_synced = FALSE]]
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_state, client_epoch,
                   client_recon, hb_res, leave_res, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: RejoinFromStale (Ripple)

    Next application consumer.poll() resets the poll timer and
    calls maybeRejoinStaleMember(): once assignment release has
    completed, transitions Stale -> Joining.
-----------------------------------------------------------*)

RejoinFromStale(c) ==
    /\ client_state[c] = "Stale"
    /\ client_meta[c].pending_cb = "None"
    /\ client_epoch' = [client_epoch EXCEPT ![c] = JOIN_GROUP_EPOCH]
    /\ client_state' = [client_state EXCEPT ![c] = TransitionClientState(@, "Joining")]
    /\ client_recon' = [client_recon EXCEPT ![c] =
                          IF @.active THEN [@ EXCEPT !.rejoined = TRUE] ELSE @]
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_assigned, client_target,
                   client_meta, clientNetVars, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: ClientRefreshMetadata (Ripple)

    Client metadata request completes after findResolvableAssignment
    found an unknown topic ID in client_target[c], refreshing
    client_meta[c].known_topics from broker_topic_parts.
-----------------------------------------------------------*)

ClientRefreshMetadata(c) ==
    /\ AllowMetadataChanges
    /\ client_state[c] = "Reconciling"
    /\ \E t \in Topics :
           t \in TopicsOf(client_target[c]) /\ broker_topic_parts[t] > 0 /\ t \notin client_meta[c].known_topics
    /\ client_meta' = [client_meta EXCEPT ![c] = [@ EXCEPT !.known_topics =
                          { t \in Topics : broker_topic_parts[t] > 0 }]]
    /\ UNCHANGED <<broker_topic_parts, coordVars, client_state, client_epoch,
                   client_assigned, client_target, client_recon, clientNetVars, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: CompleteOffloadedAssignment (Ripple)

    GroupMetadataManager.handleOffloadedConsumerTargetAssignmentResult()
    and TargetAssignmentRecordsBuilder: computes the target assignment
    from the captured snapshot and installs it for all currently active
    members (giving {} to members that joined after scheduling,
    discarding assignments for members that left in the meantime).
-----------------------------------------------------------*)

CompleteOffloadedAssignment ==
    /\ offload_task.active
    /\ LET task == offload_task
       IN IF ~group_exists \/ group_epoch < task.epoch \/ target_epoch >= task.epoch
          THEN /\ offload_task' = NoOffloadTask
               /\ UNCHANGED <<group_exists, group_epoch, group_status, target_epoch,
                              target_assign, coord_member, part_epoch, coord_topic_parts,
                              metadata_refresh_needed, coord_illegal>>
          ELSE IF AssignorMode = "Uniform"
               THEN LET raw_ta == TargetFromOwner(UniformOwnerMap(task.members, task.subscribed, task.topic_parts))
                        new_ta == [c \in Clients |-> [inc \in Incarnations |->
                                     IF coord_member[c][inc].active
                                     THEN IF inc \in task.members[c]
                                          THEN raw_ta[c][inc]
                                          ELSE {}
                                     ELSE {}]]
                    IN /\ target_assign' = new_ta
                       /\ target_epoch'  = task.epoch
                       /\ group_status'  = ComputeGroupStatus(coord_member, group_epoch, task.epoch)
                       /\ offload_task'  = NoOffloadTask
                       /\ UNCHANGED <<group_exists, group_epoch, coord_member, part_epoch,
                                      coord_topic_parts, metadata_refresh_needed, coord_illegal>>
               ELSE \E owner \in [AllPartitions -> ValidOwnerSlots] :
                        /\ IsValidOwnerMap(owner, task.members, task.subscribed, task.topic_parts)
                        /\ LET raw_ta == TargetFromOwner(owner)
                               new_ta == [c \in Clients |-> [inc \in Incarnations |->
                                            IF coord_member[c][inc].active
                                            THEN IF inc \in task.members[c]
                                                 THEN raw_ta[c][inc]
                                                 ELSE {}
                                            ELSE {}]]
                           IN /\ target_assign' = new_ta
                              /\ target_epoch'  = task.epoch
                              /\ group_status'  = ComputeGroupStatus(coord_member, group_epoch, task.epoch)
                              /\ offload_task'  = NoOffloadTask
                              /\ UNCHANGED <<group_exists, group_epoch, coord_member, part_epoch,
                                             coord_topic_parts, metadata_refresh_needed, coord_illegal>>
    /\ UNCHANGED <<broker_topic_parts, clientMemVars, clientNetVars, perturb_ctr>>

(*-----------------------------------------------------------
  ACTION: DeadMemberExpired (Ripple)

    Session timeout fires on the coordinator for an orphaned
    member that is no longer heartbeating:
      * a crashed prior incarnation (inc # c_inc[c]), OR
      * a member whose client has already entered Unsubscribed /
        Stale / Fatal (e.g. after a dropped leave heartbeat) and
        has no pending leave response.
-----------------------------------------------------------*)

DeadMemberExpired(c, inc) ==
    /\ group_exists
    /\ coord_member[c][inc].active
    /\ \/ inc # client_meta[c].inc
       \/ /\ inc = client_meta[c].inc
          /\ client_state[c] \in {"Unsubscribed", "Stale", "Fatal"}
          /\ ~client_meta[c].leave_in_prog
          /\ leave_res[c] = "None"
    /\ FenceMember(c, inc)
    /\ UNCHANGED <<broker_topic_parts, clientMemVars, clientNetVars, perturb_ctr>>

\* ****************************************************
\* TYPE CORRECTNESS
\* ****************************************************

TypeOK ==
    /\ broker_topic_parts      \in [Topics -> 0..MaxPartitionsPerTopic]
    /\ group_exists            \in BOOLEAN
    /\ group_epoch             \in 1..MaxGroupEpoch
    /\ group_status            \in GroupStatuses
    /\ target_epoch            \in 1..MaxGroupEpoch
    /\ target_assign           \in [Clients -> [Incarnations -> SUBSET AllPartitions]]
    /\ coord_member            \in [Clients -> [Incarnations -> CoordMemberType]]
    /\ part_epoch              \in [AllPartitions -> (-1)..MaxGroupEpoch]
    /\ coord_topic_parts       \in [Topics -> 0..MaxPartitionsPerTopic]
    /\ metadata_refresh_needed \in BOOLEAN
    /\ offload_task            \in OffloadTaskType
    /\ coord_illegal           \in BOOLEAN
    /\ client_state            \in [Clients -> ClientStates]
    /\ client_epoch            \in [Clients -> (-1)..MaxGroupEpoch]
    /\ client_assigned         \in [Clients -> SUBSET AllPartitions]
    /\ client_target           \in [Clients -> SUBSET AllPartitions]
    /\ client_meta             \in [Clients -> ClientMetaType]
    /\ client_recon            \in [Clients -> ReconProcType]
    /\ client_sent_fields                 \in [Clients -> SentFieldsType]
    /\ hb_res                  \in [Clients -> HbResType \cup {Nil}]
    /\ leave_res               \in [Clients -> LeaveResults]
    /\ perturb_ctr             \in 0..MaxPerturbations

\* ****************************************************
\* INVARIANTS
\* ****************************************************

\* INV: NoIllegalState
\* Neither client nor coordinator hits an illegal state transition or assertion failure.
NoIllegalState ==
    /\ ~coord_illegal
    /\ \A c \in Clients : client_state[c] \notin {"IllegalState", "Fatal"}

\* INV: NoDoubleClientAssignment
\* No two distinct live clients that are active group members may simultaneously
\* own the same partition.
NoDoubleClientAssignment ==
    ~\E c1, c2 \in Clients :
        /\ c1 # c2
        /\ coord_member[c1][client_meta[c1].inc].active
        /\ coord_member[c2][client_meta[c2].inc].active
        /\ (client_assigned[c1] \intersect client_assigned[c2]) # {}

\* INV: NoDoubleCoordAssignment
\* No two distinct active coordinator members may both hold the same partition
\* across their assigned and pending-revocation sets.
NoDoubleCoordAssignment ==
    ~\E c1, c2 \in Clients : \E i1, i2 \in Incarnations :
        /\ (c1 # c2 \/ i1 # i2)
        /\ coord_member[c1][i1].active
        /\ coord_member[c2][i2].active
        /\ LET m1 == coord_member[c1][i1]
               m2 == coord_member[c2][i2]
           IN ((m1.assigned \union m1.pending_rev) \intersect (m2.assigned \union m2.pending_rev)) # {}

\* INV: ValidPartitionEpoch
\* Every partition's recorded epoch in currentPartitionEpoch matches its unique
\* coordinator owner (or -1 iff unowned).
ValidPartitionEpoch ==
    \A p \in AllPartitions :
        IF part_epoch[p] = -1
        THEN ~\E c \in Clients : \E inc \in Incarnations :
                 /\ coord_member[c][inc].active
                 /\ (p \in coord_member[c][inc].assigned \/ p \in coord_member[c][inc].pending_rev)
        ELSE /\ \E c \in Clients : \E inc \in Incarnations :
                    /\ coord_member[c][inc].active
                    /\ (p \in coord_member[c][inc].assigned \/ p \in coord_member[c][inc].pending_rev)
                    /\ part_epoch[p] = coord_member[c][inc].member_epoch
             /\ ~\E c1, c2 \in Clients : \E i1, i2 \in Incarnations :
                    /\ (c1 # c2 \/ i1 # i2)
                    /\ coord_member[c1][i1].active
                    /\ coord_member[c2][i2].active
                    /\ (p \in coord_member[c1][i1].assigned \/ p \in coord_member[c1][i1].pending_rev)
                    /\ (p \in coord_member[c2][i2].assigned \/ p \in coord_member[c2][i2].pending_rev)

\* INV: ValidCoordMemberState
\* Coordinator member fields stay internally consistent.
ValidCoordMemberState ==
    \A c \in Clients : \A inc \in Incarnations :
        LET m == coord_member[c][inc]
        IN m.active =>
            /\ m.member_epoch >= 1
            /\ m.prev_epoch <= m.member_epoch
            /\ m.member_epoch <= target_epoch
            /\ (m.assigned \intersect m.pending_rev) = {}
            /\ (m.state = "UnrevokedPartitions") <=> (m.pending_rev # {})

\* INV: ValidTargetAssignment
\* Target assignment never double-assigns a partition, and when caught up with
\* group_epoch and metadata, assigns every existing subscribed partition cleanly.
ValidTargetAssignment ==
    /\ ~\E c1, c2 \in Clients : \E i1, i2 \in Incarnations :
           /\ (c1 # c2 \/ i1 # i2)
           /\ coord_member[c1][i1].active
           /\ coord_member[c2][i2].active
           /\ (target_assign[c1][i1] \intersect target_assign[c2][i2]) # {}
    /\ (group_exists /\ group_epoch = target_epoch /\ ~metadata_refresh_needed /\ HasActiveMembers(coord_member)) =>
           /\ \A c \in Clients : \A inc \in Incarnations :
                  coord_member[c][inc].active =>
                      \A p \in AllPartitions :
                          p \in target_assign[c][inc] =>
                              PartitionExists(p, broker_topic_parts) /\ TopicOf(p) \in coord_member[c][inc].subscribed
           /\ \A p \in AllPartitions :
                  (PartitionExists(p, broker_topic_parts) /\ TopicOf(p) \in GroupSubscribedTopics(coord_member)) =>
                      \E c \in Clients : \E inc \in Incarnations :
                          coord_member[c][inc].active /\ p \in target_assign[c][inc]

\* INV: ValidGroupState
\* Cached group_status matches ConsumerGroup.maybeUpdateGroupState(), and when
\* Stable every active member is Stable at group_epoch with no pending revocations.
ValidGroupState ==
    /\ group_status = ComputeGroupStatus(coord_member, group_epoch, target_epoch)
    /\ (group_status = "Stable") =>
           /\ group_epoch = target_epoch
           /\ \A c \in Clients : \A inc \in Incarnations :
                  coord_member[c][inc].active =>
                      LET m == coord_member[c][inc]
                      IN /\ m.state = "Stable"
                         /\ m.member_epoch = group_epoch
                         /\ m.pending_rev = {}
                         /\ (~metadata_refresh_needed => m.assigned = target_assign[c][inc])

\* INV: ValidMemberEpoch
\* Once an active member has reached target_epoch, its owned assignment cannot
\* include any partition targeted to another active member (ensuring offsets of
\* revoked partitions are committed before advancing epoch).
ValidMemberEpoch ==
    \A c \in Clients :
        LET inc == client_meta[c].inc
        IN (coord_member[c][inc].active /\ client_epoch[c] = target_epoch) =>
               ~\E c2 \in Clients : \E i2 \in Incarnations :
                   /\ (c2 # c \/ i2 # inc)
                   /\ coord_member[c2][i2].active
                   /\ (client_assigned[c] \intersect target_assign[c2][i2]) # {}

\* INV: ValidClientState
\* Client-side LocalAssignment invariants match AbstractMembershipManager.
ValidClientState ==
    \A c \in Clients :
        /\ (client_state[c] = "Stable") => (TargetAssignmentReconciled(c) /\ client_epoch[c] > 0)
        /\ (client_state[c] = "Reconciling") => ~TargetAssignmentReconciled(c)
        /\ (client_meta[c].target_sync \in {"None", "Unreconciled"}) => (client_assigned[c] = {})
        /\ (client_meta[c].target_sync = "None") => (client_target[c] = {})

\* ****************************************************
\* LIVENESS & ACTION PROPERTIES
\* ****************************************************

\* Once finite perturbations finish, the group converges and stays converged.
GroupStabilizes ==
    <>[]Converged

\* No client remains permanently stuck in any transient membership state.
NoStuckClientState ==
    \A c \in Clients :
        /\ (client_state[c] = "Joining")        ~> (client_state[c] # "Joining")
        /\ (client_state[c] = "Reconciling")    ~> (client_state[c] # "Reconciling")
        /\ (client_state[c] = "Acknowledging")  ~> (client_state[c] # "Acknowledging")
        /\ (client_state[c] = "Fenced")         ~> (client_state[c] # "Fenced")
        /\ (client_state[c] = "PrepareLeaving") ~> (client_state[c] # "PrepareLeaving")
        /\ (client_state[c] = "Leaving")        ~> (client_state[c] # "Leaving")
        /\ (client_state[c] = "Stale")          ~> (client_state[c] # "Stale")

\* No active coordinator member remains permanently stuck revoking or waiting on unreleased partitions.
NoStuckCoordMemberState ==
    \A c \in Clients : \A inc \in Incarnations :
        /\ (coord_member[c][inc].active /\ coord_member[c][inc].state = "UnrevokedPartitions")
               ~> (~coord_member[c][inc].active \/ coord_member[c][inc].state # "UnrevokedPartitions")
        /\ (coord_member[c][inc].active /\ coord_member[c][inc].state = "UnreleasedPartitions")
               ~> (~coord_member[c][inc].active \/ coord_member[c][inc].state # "UnreleasedPartitions")

\* Action properties: epoch monotonicity
GroupEpochIsMonotonic ==
    [][group_epoch' >= group_epoch]_vars

CoordMemberEpochIsMonotonic ==
    [][\A c \in Clients : \A inc \in Incarnations :
           (coord_member[c][inc].active /\ coord_member'[c][inc].active) =>
               coord_member'[c][inc].member_epoch >= coord_member[c][inc].member_epoch]_vars

ClientMemberEpochIsMonotonic ==
    [][\A c \in Clients :
           (client_meta'[c].inc = client_meta[c].inc /\ client_epoch[c] > 0 /\ client_epoch'[c] > 0) =>
               client_epoch'[c] >= client_epoch[c]]_vars

\* ****************************************************
\* INIT, NEXT and SPEC
\* ****************************************************

InitKnownTopics ==
    IF InitPartitionsPerTopic > 0 THEN Topics ELSE {}

InitClientMeta == [
    inc           |-> 0,
    subscribed    |-> Topics,
    known_topics  |-> InitKnownTopics,
    target_sync   |-> "None",
    pending_cb    |-> "None",
    leave_in_prog |-> FALSE
]

Init ==
    /\ broker_topic_parts      = [t \in Topics |-> InitPartitionsPerTopic]
    /\ group_exists            = FALSE
    /\ group_epoch             = 1
    /\ group_status            = "Empty"
    /\ target_epoch            = 1
    /\ target_assign           = EmptyAssignMap
    /\ coord_member            = [c \in Clients |-> [inc \in Incarnations |-> NoCoordMember]]
    /\ part_epoch              = [p \in AllPartitions |-> -1]
    /\ coord_topic_parts       = ZeroTopicParts
    /\ metadata_refresh_needed = TRUE
    /\ offload_task            = NoOffloadTask
    /\ coord_illegal           = FALSE
    /\ client_state            = [c \in Clients |-> "Joining"]
    /\ client_epoch            = [c \in Clients |-> JOIN_GROUP_EPOCH]
    /\ client_assigned         = [c \in Clients |-> {}]
    /\ client_target           = [c \in Clients |-> {}]
    /\ client_meta             = [c \in Clients |-> InitClientMeta]
    /\ client_recon            = [c \in Clients |-> NoRecon]
    /\ client_sent_fields                 = [c \in Clients |-> SentFieldsReset]
    /\ hb_res                  = [c \in Clients |-> Nil]
    /\ leave_res               = [c \in Clients |-> "None"]
    /\ perturb_ctr             = 0

Stones ==
    \/ \E c \in Clients :
        \/ \E sub \in (SUBSET Topics) \ {{}} : ChangeSubscription(c, sub)
        \/ StartLeaveGroup(c)
        \/ \E sub \in (SUBSET Topics) \ {{}} : Resubscribe(c, sub)
        \/ PollTimerExpired(c)
        \/ ClientCrash(c)
        \/ LiveMemberExpired(c)
        \/ DropHeartbeatRequest(c)
        \/ DropHeartbeatResponse(c)
    \/ \E t \in Topics :
        \/ CreateTopic(t)
        \/ AddPartition(t)
        \/ DeleteTopic(t)

Ripples ==
    \/ \E c \in Clients :
        \/ CallHeartbeat(c)
        \/ CallHeartbeatInlineAssign(c)
        \/ CallLeaveHeartbeat(c)
        \/ HandleHeartbeatResponse(c)
        \/ HandleLeaveResponse(c)
        \/ StartReconciliation(c)
        \/ CompleteReconciliation(c)
        \/ CompleteLeaveCallbacks(c)
        \/ CompleteFencedCallback(c)
        \/ CompleteStaleRelease(c)
        \/ RejoinFromStale(c)
        \/ ClientRefreshMetadata(c)
        \/ \E inc \in Incarnations : DeadMemberExpired(c, inc)
    \/ CompleteOffloadedAssignment

\* NOT PART OF THE PROTOCOL (allows TLC/warpspec deadlock checking on finite-budget
\* safety configs to detect genuine non-converged deadlocks while permitting
\* stuttering once Converged holds).
Quiescent ==
    /\ Converged
    /\ UNCHANGED vars

Next == Stones \/ Ripples \/ Quiescent

Fairness ==
    /\ \A c \in Clients :
        /\ WF_vars(CallHeartbeat(c))
        /\ WF_vars(CallHeartbeatInlineAssign(c))
        /\ WF_vars(CallLeaveHeartbeat(c))
        /\ WF_vars(HandleHeartbeatResponse(c))
        /\ WF_vars(HandleLeaveResponse(c))
        /\ WF_vars(StartReconciliation(c))
        /\ WF_vars(CompleteReconciliation(c))
        /\ WF_vars(CompleteLeaveCallbacks(c))
        /\ WF_vars(CompleteFencedCallback(c))
        /\ WF_vars(CompleteStaleRelease(c))
        /\ WF_vars(RejoinFromStale(c))
        /\ WF_vars(ClientRefreshMetadata(c))
        /\ \A inc \in Incarnations : WF_vars(DeadMemberExpired(c, inc))
    /\ WF_vars(CompleteOffloadedAssignment)

Spec         == Init /\ [][Next]_vars
LivenessSpec == Init /\ [][Next]_vars /\ Fairness

\* Scenario-specific specification: zero network faults (excludes DropHeartbeatRequest
\* and DropHeartbeatResponse) — reproduces Issue #1b purely via CreateTopic + client metadata lag.
NoNetworkDropStones ==
    \/ \E c \in Clients :
        \/ \E sub \in (SUBSET Topics) \ {{}} : ChangeSubscription(c, sub)
        \/ StartLeaveGroup(c)
        \/ \E sub \in (SUBSET Topics) \ {{}} : Resubscribe(c, sub)
        \/ PollTimerExpired(c)
        \/ ClientCrash(c)
        \/ LiveMemberExpired(c)
    \/ \E t \in Topics :
        \/ CreateTopic(t)
        \/ AddPartition(t)
        \/ DeleteTopic(t)

NoNetworkDropSpec == Init /\ [][NoNetworkDropStones \/ Ripples \/ Quiescent]_vars

=============================================================================
