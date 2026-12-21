------------------------------ MODULE TxnLayer -----------------------------
(***************************************************************************)
(* L1 `TxnLayer` -- WiredTiger's transaction layer: snapshots, the         *)
(* visibility machinery, and timestamp governance.                         *)
(*                                                                         *)
(* Code counterparts (see formal/model-map.html):                          *)
(*   snapshot computation  __wt_txn_get_snapshot   src/txn/txn.c           *)
(*   visibility            __wt_txn_visible / _all src/include/txn_inline.h*)
(*   global timestamps     oldest_id, stable_timestamp, durable_timestamp  *)
(*                                                 src/include/txn.h       *)
(*   per-txn snapshot      snap_min / snap_max     src/include/txn.h       *)
(*                                                                         *)
(* Refinement: this module extends ATxn (L0).  The ATxn variables are kept *)
(* verbatim in the state (identity refinement mapping), except readTs,     *)
(* which L1 sets to the stable timestamp at Begin -- the concrete image of *)
(* "choose a snapshot".  The WT-flavored additions are the per-transaction *)
(* snapshot set and the global timestamp governance variables.             *)
(*                                                                         *)
(* Prepared transactions: a transaction may prepare (`__wt_txn_prepare`),  *)
(* which conflict-checks and freezes its writes.  WT holds the write locks *)
(* of a prepared transaction until commit/rollback, so no other            *)
(* transaction may write those keys while it stays prepared; the prepared  *)
(* commit itself is unconditional.  Preparation is externally invisible at *)
(* L0 (crash-free), so it refines to a stuttering step; it becomes         *)
(* externally visible at L3, where a prepared transaction's writes are     *)
(* durable and recovery must resolve them.                                 *)
(*                                                                         *)
(* What L1 does NOT model: version storage split across history store and  *)
(* pages, eviction, rollback-to-stable (L2), and the crash/durability      *)
(* model (L3).  `durable` is carried here only as a monotone counter that  *)
(* L3 will constrain; prepare/durable timestamps arrive at L3 too.         *)
(***************************************************************************)
EXTENDS ATxn

VARIABLES snapshot,   (* t |-> set of commit timestamps visible to t *)
          phase,      (* t |-> "none" | "active" | "prepared": WT txn state   *)
          oldest,     (* WT oldest_id / snap_min floor: no active txn may read below it *)
          stable,     (* WT stable_timestamp: prefix of committed timestamps *)
          durable     (* WT durable_timestamp: recovery frontier; constrained at L3 *)

tlvars == <<version, txnStatus, writes, readTs, commitTs, now,
            snapshot, phase, oldest, stable, durable>>

(* s has been consumed by some committed transaction. *)
Committed(s) == \E u \in Txn : txnStatus[u] = "committed" /\ commitTs[u] = s

(* Snapshot of a transaction beginning at stable time `st`. *)
SnapshotAt(st) == {s \in Ts : s <= st /\ (s = 0 \/ Committed(s))}

TLTypeOK ==
  /\ TypeOK
  /\ snapshot \in [Txn -> SUBSET Ts]
  /\ phase    \in [Txn -> {"none", "active", "prepared"}]
  /\ oldest   \in Ts
  /\ stable   \in Ts
  /\ durable  \in Ts

(* The stable timestamp is a prefix of committed timestamps: everything at
   or below it has committed.  This is what makes a snapshot taken at
   `stable` complete. *)
StablePrefix == \A s \in Ts : s <= stable => (s = 0 \/ Committed(s))

(* Snapshots are sound and complete wrt the read timestamp:
   sound      -- visible timestamps are committed and within the snapshot
   complete   -- every committed timestamp within the snapshot is visible *)
SnapshotSound(t) ==
  \A s \in snapshot[t] : (s = 0 \/ Committed(s)) /\ s <= readTs[t]

SnapshotComplete(t) ==
  \A s \in Ts : (Committed(s) /\ s <= readTs[t]) => s \in snapshot[t]

(* The read timestamp is the top of the stored snapshot.  It equals the
   stable timestamp *at Begin*; `stable` may advance afterwards, so the
   invariant is stated against the snapshot, which does not move. *)
TimestampOrder == oldest <= stable /\ durable <= now /\ stable <= now

(* WT: the oldest timestamp never passes an active transaction's snapshot. *)
OldestFloor ==
  \A t \in Txn : txnStatus[t] = "active" => oldest <= readTs[t]

(* A transaction's WT phase agrees with its abstract status. *)
PhaseOK ==
  /\ \A t \in Txn : txnStatus[t] # "active" => phase[t] = "none"
  /\ \A t \in Txn : txnStatus[t] = "active" => phase[t] \in {"active", "prepared"}

(* Prepared transactions hold exclusive claims on their written keys (WT
   keeps their write locks until commit/rollback). *)
ClaimExclusivity ==
  \A a, b \in Txn :
    (phase[a] = "prepared" /\ phase[b] = "prepared" /\ a # b) =>
      \A k \in Key : k \notin WrittenKeys(a) \/ k \notin WrittenKeys(b)

NoClaimOverlap(t) ==
  \A k \in WrittenKeys(t) : \A u \in Txn :
    (phase[u] = "prepared" /\ u # t) => k \notin WrittenKeys(u)

(* While a transaction is prepared, every version of a key it wrote is
   within its snapshot: nobody could have added one (claims), and Prepare
   checked those that existed.  This is what makes the unconditional
   PreparedCommit satisfy ATxn's NoWWConflict. *)
PreparedSafe(t) ==
  phase[t] = "prepared" =>
    \A k \in WrittenKeys(t) : \A s \in Ts :
      version[k][s] # NoVal => s <= readTs[t]

TLInit ==
  /\ Init
  /\ snapshot = [t \in Txn |-> {}]
  /\ phase    = [t \in Txn |-> "none"]
  /\ oldest   = 0
  /\ stable   = 0
  /\ durable  = 0

TLBegin(t) ==
  /\ txnStatus[t] = "idle"
  /\ stable <= now
  /\ txnStatus' = [txnStatus EXCEPT ![t] = "active"]
  /\ readTs'    = [readTs EXCEPT ![t] = stable]
  /\ writes'    = [writes EXCEPT ![t] = [k \in Key |-> NoVal]]
  /\ snapshot'  = [snapshot EXCEPT ![t] = SnapshotAt(stable)]
  /\ phase'     = [phase EXCEPT ![t] = "active"]
  /\ UNCHANGED <<version, commitTs, now, oldest, stable, durable>>

(* Writes freeze at prepare, and a prepared transaction's write locks
   block other transactions from writing its keys. *)
TLWrite(t, k, v) ==
  /\ Write(t, k, v)
  /\ phase[t] = "active"
  /\ \A u \in Txn : (phase[u] = "prepared" /\ u # t) => k \notin WrittenKeys(u)
  /\ UNCHANGED <<snapshot, phase, oldest, stable, durable>>

TLAbort(t) ==
  /\ Abort(t)
  /\ snapshot' = [snapshot EXCEPT ![t] = {}]
  /\ phase'    = [phase EXCEPT ![t] = "none"]
  /\ UNCHANGED <<oldest, stable, durable>>

(* WT conflict detection: a written key may not have any version outside
   the transaction's snapshot.  SnapshotSound/Complete make this equivalent
   to ATxn's NoWWConflict (refinement obligation OB-3). *)
SnapshotNoConflict(t) ==
  \A k \in WrittenKeys(t) : \A s \in Ts : version[k][s] # NoVal => s \in snapshot[t]

TLCommit(t) ==
  /\ txnStatus[t] = "active"
  /\ phase[t] = "active"
  /\ SnapshotNoConflict(t)
  /\ NoClaimOverlap(t)
  /\ \E c \in Ts :
       /\ c > now
       /\ commitTs'  = [commitTs EXCEPT ![t] = c]
       /\ now'       = c
       /\ version'   = [k \in Key |-> IF k \in WrittenKeys(t)
                                      THEN [version[k] EXCEPT ![c] = writes[t][k]]
                                      ELSE version[k]]
  /\ txnStatus' = [txnStatus EXCEPT ![t] = "committed"]
  /\ writes'    = [writes EXCEPT ![t] = [k \in Key |-> NoVal]]
  /\ phase'     = [phase EXCEPT ![t] = "none"]
  /\ UNCHANGED <<readTs, snapshot, oldest, stable, durable>>

(* __wt_txn_prepare: conflict-check, then freeze.  The shared state is
   untouched (preparation is invisible at L0), only the WT phase moves. *)
TLPrepare(t) ==
  /\ txnStatus[t] = "active"
  /\ phase[t] = "active"
  /\ SnapshotNoConflict(t)
  /\ NoClaimOverlap(t)
  /\ phase' = [phase EXCEPT ![t] = "prepared"]
  /\ UNCHANGED <<version, txnStatus, writes, readTs, commitTs, now,
                 snapshot, oldest, stable, durable>>

(* Commit of a prepared transaction: unconditional.  WT resolved all
   conflicts at prepare time and holds the write locks since; the invariant
   PreparedSafe(t) carries the argument that no conflicting version can
   have appeared. *)
TLPreparedCommit(t) ==
  /\ txnStatus[t] = "active"
  /\ phase[t] = "prepared"
  /\ \E c \in Ts :
       /\ c > now
       /\ commitTs'  = [commitTs EXCEPT ![t] = c]
       /\ now'       = c
       /\ version'   = [k \in Key |-> IF k \in WrittenKeys(t)
                                      THEN [version[k] EXCEPT ![c] = writes[t][k]]
                                      ELSE version[k]]
  /\ txnStatus' = [txnStatus EXCEPT ![t] = "committed"]
  /\ writes'    = [writes EXCEPT ![t] = [k \in Key |-> NoVal]]
  /\ phase'     = [phase EXCEPT ![t] = "none"]
  /\ UNCHANGED <<readTs, snapshot, oldest, stable, durable>>

(* Reads are unchanged from ATxn: in L1 the visibility machinery justifies
   them rather than implementing them differently.  The structural split of
   version storage (history store vs pages) arrives at L2, where reads
   route through VisibleVal below. *)
TLRead(t, k, v) ==
  /\ Read(t, k, v)
  /\ UNCHANGED <<snapshot, phase, oldest, stable, durable>>

(* Value visible to t through the snapshot machinery: the newest version
   whose timestamp is a member of the snapshot.  Under SnapshotSound and
   SnapshotComplete this equals SnapVal(k, readTs[t], t)
   (refinement obligation OB-4; it is the shape of the argument L2 needs). *)
MaxVersionTsIn(k, S) ==
  CHOOSE s \in S :
    /\ version[k][s] # NoVal
    /\ \A u \in S : version[k][u] # NoVal => u <= s

VisibleVal(k, t) ==
  IF \E s \in snapshot[t] : version[k][s] # NoVal
  THEN version[k][MaxVersionTsIn(k, snapshot[t])]
  ELSE NoVal

(* ---- Timestamp governance ------------------------------------------- *)

(* Stable advances over committed prefixes only. *)
AdvanceStable(to) ==
  /\ to \in Ts
  /\ stable < to
  /\ to <= now
  /\ \A s \in Ts : s <= to => (s = 0 \/ Committed(s))
  /\ stable' = to
  /\ UNCHANGED <<version, txnStatus, writes, readTs, commitTs, now,
                 snapshot, phase, oldest, durable>>

AdvanceOldest(to) ==
  /\ to \in Ts
  /\ oldest <= to
  /\ to <= stable
  /\ \A t \in Txn : txnStatus[t] = "active" => to <= readTs[t]
  /\ oldest' = to
  /\ UNCHANGED <<version, txnStatus, writes, readTs, commitTs, now,
                 snapshot, phase, stable, durable>>

(* Recovery frontier; only monotonicity is modeled at L1.  L3 constrains
   what crash recovery guarantees about it. *)
AdvanceDurable(to) ==
  /\ to \in Ts
  /\ durable <= to
  /\ to <= now
  /\ durable' = to
  /\ UNCHANGED <<version, txnStatus, writes, readTs, commitTs, now,
                 snapshot, phase, oldest, stable>>

TLNext ==
  \E t \in Txn :
    \/ TLBegin(t)
    \/ \E k \in Key, v \in Value : TLWrite(t, k, v)
    \/ TLCommit(t)
    \/ TLPrepare(t)
    \/ TLPreparedCommit(t)
    \/ TLAbort(t)
    \/ \E k \in Key, v \in Value \cup {NoVal} : TLRead(t, k, v)
  \/ \E to \in Ts :
    \/ AdvanceStable(to)
    \/ AdvanceOldest(to)
    \/ AdvanceDurable(to)

TL == TLInit /\ [][TLNext]_tlvars

(* The snapshot of an active transaction is exactly its read prefix:
   every committed timestamp at or below readTs, and nothing else.  Stated
   as a biconditional (not a set equality): the proofs consume membership
   facts, and the comprehension-equality form exhausts the backends. *)
SnapshotExact(t) ==
  txnStatus[t] = "active" =>
    /\ snapshot[t] # {}
    /\ readTs[t] <= stable
    /\ \A s \in Ts :
         (s \in snapshot[t]) <=> (s <= readTs[t] /\ (s = 0 \/ Committed(s)))

TLInv ==
  /\ TLTypeOK
  /\ StablePrefix
  /\ TimestampOrder
  /\ OldestFloor
  /\ PhaseOK
  /\ ClaimExclusivity
  /\ ATxnOK
  /\ \A t \in Txn : SnapshotExact(t)
  /\ \A t \in Txn : PreparedSafe(t)
  /\ \A t \in Txn :
       txnStatus[t] \in {"idle", "aborted"} => snapshot[t] = {}

(***************************************************************************)
(* Refinement                                                              *)
(***************************************************************************)

THEOREM Refinement == TL => Spec

(* Snapshot-consistency property L1 owes L0's clients: for live
   transactions the snapshot machinery agrees with the abstract read.
   Discharged with OB-4. *)
THEOREM SnapshotConsistency ==
  TL => [](\A t \in Txn, k \in Key :
             txnStatus[t] = "active" =>
               VisibleVal(k, t) = SnapVal(k, readTs[t], t))

(***************************************************************************)
(* Proof obligations (milestone M2, TLAPS):                                *)
(*                                                                         *)
(* OB-1  TLInit => TLInv, and TLInv /\ TLNext => TLInv'.                   *)
(* OB-2  TLInit => Init.                                                   *)
(* OB-3  TLInv /\ TLCommit(t) => NoWWConflict(t): SnapshotNoConflict gives *)
(*       membership; SnapshotExact turns it into s <= readTs[t].           *)
(*       TLInv /\ TLPreparedCommit(t) => NoWWConflict(t) comes directly    *)
(*       from PreparedSafe(t).                                             *)
(* OB-4  TLInv => VisibleVal(k, t) = SnapVal(k, readTs[t], t) for active   *)
(*       t (from SnapshotExact).                                           *)
(* OB-5  TLNext => Next \/ UNCHANGED vars, hence TL => Spec: TLBegin       *)
(*       satisfies Begin with r = stable; TLPrepare and Advance* stutter   *)
(*       on vars; TLPreparedCommit satisfies Commit via OB-3.              *)
(***************************************************************************)

(***************************************************************************)
(* Proofs (TLAPS).                                                         *)
(***************************************************************************)

(* ---- OB-2: initialization ---- *)

THEOREM TLInitOK == TLInit => Init
  BY SMTT(60) DEF TLInit, Init

(* ---- OB-3: concrete conflict checks imply the abstract one ---- *)

(* Leaf lemmas take the invariant components they need as explicit
   hypotheses, and proofs stay FLAT (single-level BY): this tlapm build
   drops enclosing ASSUME facts inside nested CASE/QED steps, so nesting
   under ASSUME silently unproves.  Bridging lemmas decompose TLInv once. *)

LEMMA TLInvGivesSnapExact == \A t \in Txn : TLInv => SnapshotExact(t)
  BY DEF TLInv

LEMMA TLInvGivesStableFacts == TLInv => stable \in Ts /\ stable <= now
  BY DEF TLInv, TLTypeOK, TimestampOrder

LEMMA SnapExactGivesLe ==
  \A t \in Txn, s \in Ts :
    SnapshotExact(t) /\ txnStatus[t] = "active" /\ s \in snapshot[t]
      => s <= readTs[t]
  BY DEF SnapshotExact

LEMMA SnapConflictImpliesNoWW ==
  \A t \in Txn :
    SnapshotExact(t) /\ txnStatus[t] = "active" /\ SnapshotNoConflict(t)
      => NoWWConflict(t)
<1>. QED
  BY SnapExactGivesLe DEF SnapshotNoConflict, NoWWConflict, WrittenKeys

LEMMA TLCommitImpliesCommit ==
  \A t \in Txn : TLInv /\ TLCommit(t) => Commit(t)
  BY TLInvGivesSnapExact, SnapConflictImpliesNoWW
     DEF TLCommit, SnapshotNoConflict, Commit, CommitAt

LEMMA TLPreparedCommitImpliesCommit ==
  \A t \in Txn : TLInv /\ TLPreparedCommit(t) => Commit(t)
  BY DEF TLInv, TLPreparedCommit, PreparedSafe, NoWWConflict, WrittenKeys,
            Commit, CommitAt

(* ---- OB-5: every concrete step is an abstract step or an L1-private one ---- *)

LEMMA TLBeginImpliesBegin ==
  \A t \in Txn : TLInv /\ TLBegin(t) => Begin(t)
  BY TLInvGivesStableFacts DEF TLBegin, Begin, BeginAt

LEMMA TLWriteImpliesWrite ==
  \A t \in Txn, k \in Key, v \in Value : TLInv /\ TLWrite(t, k, v) => Write(t, k, v)
  BY DEF TLWrite, Write

LEMMA TLAbortImpliesAbort ==
  \A t \in Txn : TLInv /\ TLAbort(t) => Abort(t)
  BY DEF TLAbort, Abort

LEMMA TLPrepareStutters ==
  \A t \in Txn : TLPrepare(t) => UNCHANGED vars
  BY DEF TLPrepare, vars

LEMMA TLReadImpliesRead ==
  \A t \in Txn, k \in Key, v \in Value \cup {NoVal} :
    TLInv /\ TLRead(t, k, v) => Read(t, k, v)
  BY DEF TLRead, Read

LEMMA AdvanceStableStutters == \A to \in Ts : AdvanceStable(to) => UNCHANGED vars
  BY DEF AdvanceStable, vars

LEMMA AdvanceOldestStutters == \A to \in Ts : AdvanceOldest(to) => UNCHANGED vars
  BY DEF AdvanceOldest, vars

LEMMA AdvanceDurableStutters == \A to \in Ts : AdvanceDurable(to) => UNCHANGED vars
  BY DEF AdvanceDurable, vars

LEMMA TLNextImpliesAbstract ==
  TLInv /\ TLNext => Next \/ UNCHANGED vars
<1>. QED
  BY TLBeginImpliesBegin, TLWriteImpliesWrite, TLCommitImpliesCommit,
     TLPreparedCommitImpliesCommit, TLAbortImpliesAbort, TLPrepareStutters,
     TLReadImpliesRead, AdvanceStableStutters, AdvanceOldestStutters,
     AdvanceDurableStutters
  DEF TLNext, Next, TLCommit, TLPrepare, TLPreparedCommit

THEOREM Refinement == TL => Spec
<1>1. TLInit => Init BY TLInitOK
<1>2. TLNext => Next \/ UNCHANGED vars BY TLNextImpliesAbstract
<1>3. tlvars' = tlvars => vars' = vars BY DEF tlvars, vars
<1>4. TLInit /\ [][TLNext]_tlvars => [][Next]_vars
  BY <1>2, <1>3, PTL DEF TLNext, Next, vars, tlvars
<1>5. QED BY <1>1, <1>4, PTL DEF TL, TLInit, Spec, Init
=============================================================================
