------------------------------- MODULE ATxn -------------------------------
(***************************************************************************)
(* L0 `ATxn` -- abstract specification of WiredTiger's external            *)
(* transactional key-value API.                                            *)
(*                                                                         *)
(* Semantics: a timestamp-ordered commit log with snapshot-isolation       *)
(* reads.  Every commit consumes a fresh commit timestamp; every           *)
(* transaction reads a snapshot fixed at Begin.  No crash, no disk, no     *)
(* cache: durability enters via the concrete layers (formal/README.md).    *)
(*                                                                         *)
(* Encoding notes (this tlapm build):                                      *)
(*  - function updates MUST be pointwise equalities with explicit          *)
(*    disequality guards: the SMT encoding of EXCEPT is guarded by         *)
(*    unreachable FunDom memberships and cannot be instantiated;           *)
(*  - Init/TypeOK use function literals / function-set membership: TLC     *)
(*    cannot construct initial states from pointwise constraints, and      *)
(*    this form is SMT-provable;                                           *)
(*  - every ASSUME fact used by a proof must be named in its BY clause.    *)
(*                                                                         *)
(* Refinement: TxnLayer (L1, formal/specs/TxnLayer.tla) refines this       *)
(* module; the shared variables below are the refinement image of L1       *)
(* state.                                                                  *)
(***************************************************************************)
EXTENDS TLAPS, Integers, FiniteSets

CONSTANTS Key,      (* set of keys *)
          Value,    (* set of storable values *)
          Txn,      (* set of transaction identifiers *)
          MaxTs     (* upper bound on timestamps; bounds Ts for TLC runs *)

CONSTANT NoVal      (* marker: no version / no buffered write *)
ASSUME NoValNotAValue == NoVal \notin Value
ASSUME MaxTsIsNat == MaxTs \in Nat
ASSUME TxnIsFinite == IsFiniteSet(Txn)

Ts == 0 .. MaxTs    (* timestamp domain; 0 is reserved: no commit at ts 0 *)

(***************************************************************************)
(* State:                                                                  *)
(*   version[k][s] -- value committed at timestamp s (NoVal if none)       *)
(*   txnStatus[t]  -- idle | active | committed | aborted                  *)
(*   writes[t][k]  -- buffered write inside a transaction (NoVal if none)  *)
(*   readTs[t]     -- snapshot timestamp fixed at Begin                    *)
(*   commitTs[t]   -- commit timestamp of t (0 if not committed)           *)
(*   now           -- greatest commit timestamp assigned so far            *)
(***************************************************************************)
VARIABLES version, txnStatus, writes, readTs, commitTs, now

vars == <<version, txnStatus, writes, readTs, commitTs, now>>

TypeOK ==
  /\ version   \in [Key -> [Ts -> Value \cup {NoVal}]]
  /\ txnStatus \in [Txn -> {"idle", "active", "committed", "aborted"}]
  /\ writes    \in [Txn -> [Key -> Value \cup {NoVal}]]
  /\ readTs    \in [Txn -> Ts]
  /\ commitTs  \in [Txn -> Ts]
  /\ now       \in Ts

Init ==
  /\ version   = [k \in Key |-> [s \in Ts |-> NoVal]]
  /\ txnStatus = [t \in Txn  |-> "idle"]
  /\ writes    = [t \in Txn  |-> [k \in Key |-> NoVal]]
  /\ readTs    = [t \in Txn  |-> 0]
  /\ commitTs  = [t \in Txn  |-> 0]
  /\ now       = 0

WrittenKeys(t) == {k \in Key : writes[t][k] # NoVal}

(* Latest version of k with timestamp <= r.  The chosen timestamp is unique
   (the maximum), so this is a well-defined function of the state. *)
LatestVersionTs(k, r) ==
  CHOOSE s \in Ts :
    /\ version[k][s] # NoVal
    /\ s <= r
    /\ \A u \in Ts : (version[k][u] # NoVal /\ u <= r) => u <= s

(* The value a read of k in a transaction reading snapshot r returns: the
   transaction's own buffered write wins, else the latest committed version
   at or below r. *)
SnapVal(k, r, t) ==
  IF writes[t][k] # NoVal
  THEN writes[t][k]
  ELSE IF \E s \in Ts : version[k][s] # NoVal /\ s <= r
       THEN version[k][LatestVersionTs(k, r)]
       ELSE NoVal

(* Begin fixes the transaction's snapshot at some r <= now.  The abstract
   API permits any prefix timestamp; the concrete layer (TxnLayer) always
   chooses r = stable, which is why Begin is nondeterministic here. *)
(* Each action carries BOTH a TLC-constructible function-literal
   assignment and the pointwise equalities the backends instantiate. *)
BeginAt(t, r) ==
  /\ txnStatus[t] = "idle"
  /\ r <= now
  /\ txnStatus' = [u \in Txn |-> IF u = t THEN "active" ELSE txnStatus[u]]
  /\ txnStatus'[t] = "active"
  /\ \A u \in Txn : u # t => txnStatus'[u] = txnStatus[u]
  /\ readTs' = [u \in Txn |-> IF u = t THEN r ELSE readTs[u]]
  /\ readTs'[t] = r
  /\ \A u \in Txn : u # t => readTs'[u] = readTs[u]
  /\ writes' = [u \in Txn |-> [k \in Key |-> NoVal]]
  /\ \A u \in Txn, k \in Key : writes'[u][k] = NoVal
  /\ UNCHANGED <<version, commitTs, now>>

Begin(t) == \E r \in Ts : BeginAt(t, r)

Write(t, k, v) ==
  /\ txnStatus[t] = "active"
  /\ v \in Value
  /\ writes' = [u \in Txn |-> IF u = t
                               THEN [k2 \in Key |-> IF k2 = k THEN v ELSE writes[t][k2]]
                               ELSE writes[u]]
  /\ writes'[t][k] = v
  /\ \A k2 \in Key : k2 # k => writes'[t][k2] = writes[t][k2]
  /\ \A t2 \in Txn : t2 # t => \A k2 \in Key : writes'[t2][k2] = writes[t2][k2]
  /\ UNCHANGED <<version, txnStatus, readTs, commitTs, now>>

(* First-committer-wins on write-write conflicts: no key written by t may
   have gained a version outside t's snapshot, i.e. at ts > readTs[t]. *)
NoWWConflict(t) ==
  \A k \in WrittenKeys(t) : \A s \in Ts : version[k][s] # NoVal => s <= readTs[t]

CommitAt(t, c) ==
  /\ txnStatus[t] = "active"
  /\ NoWWConflict(t)
  /\ c > now
  /\ commitTs' = [u \in Txn |-> IF u = t THEN c ELSE commitTs[u]]
  /\ commitTs'[t] = c
  /\ \A u \in Txn : u # t => commitTs'[u] = commitTs[u]
  /\ now' = c
  /\ version' = [k \in Key |-> [s \in Ts |-> IF k \in WrittenKeys(t) /\ s = c
                                  THEN writes[t][k]
                                  ELSE version[k][s]]]
  /\ \A k \in Key, s \in Ts :
       version'[k][s] = IF k \in WrittenKeys(t) /\ s = c
                        THEN writes[t][k]
                        ELSE version[k][s]
  /\ txnStatus' = [u \in Txn |-> IF u = t THEN "committed" ELSE txnStatus[u]]
  /\ txnStatus'[t] = "committed"
  /\ \A u \in Txn : u # t => txnStatus'[u] = txnStatus[u]
  /\ writes' = [u \in Txn |-> [k \in Key |-> NoVal]]
  /\ \A u \in Txn, k \in Key : writes'[u][k] = NoVal
  /\ UNCHANGED <<readTs>>

Commit(t) == \E c \in Ts : CommitAt(t, c)

Abort(t) ==
  /\ txnStatus[t] = "active"
  /\ txnStatus' = [u \in Txn |-> IF u = t THEN "aborted" ELSE txnStatus[u]]
  /\ txnStatus'[t] = "aborted"
  /\ \A u \in Txn : u # t => txnStatus'[u] = txnStatus[u]
  /\ writes' = [u \in Txn |-> [k \in Key |-> NoVal]]
  /\ \A u \in Txn, k \in Key : writes'[u][k] = NoVal
  /\ UNCHANGED <<version, readTs, commitTs, now>>

(* A read is an observable stuttering step: it constrains v to the value the
   snapshot semantics dictate.  Refinement of Read is where the concrete
   layers discharge their visibility arguments. *)
Read(t, k, v) ==
  /\ txnStatus[t] = "active"
  /\ v = SnapVal(k, readTs[t], t)
  /\ UNCHANGED vars

Next ==
  \E t \in Txn :
    \/ Begin(t)
    \/ \E k \in Key, v \in Value : Write(t, k, v)
    \/ Commit(t)
    \/ Abort(t)
    \/ \E k \in Key, v \in Value \cup {NoVal} : Read(t, k, v)

Spec == Init /\ [][Next]_vars

(***************************************************************************)
(* Safety properties.                                                      *)
(***************************************************************************)

(* Commit timestamps are unique. *)
UniqueCommits ==
  \A t1, t2 \in Txn :
    (commitTs[t1] # 0 /\ commitTs[t2] # 0 /\ commitTs[t1] = commitTs[t2]) => t1 = t2

(* A committed transaction's timestamp never exceeds `now`. *)
CommitsLeNow == \A t \in Txn : commitTs[t] # 0 => commitTs[t] <= now

(* Every version is a committed value at a timestamp <= now. *)
VersionsAreCommits ==
  \A k \in Key, s \in Ts :
    version[k][s] # NoVal =>
      /\ s <= now
      /\ \E t \in Txn : txnStatus[t] = "committed" /\ commitTs[t] = s

ATxnOK == TypeOK /\ UniqueCommits /\ CommitsLeNow /\ VersionsAreCommits

(***************************************************************************)
(* Proofs (TLAPS).                                                         *)
(***************************************************************************)

THEOREM InitTypeOK == Init => TypeOK
  BY SMTT(300) DEF Init, TypeOK

LEMMA BeginAtPresTypeOK == \A t \in Txn, r \in Ts : TypeOK /\ BeginAt(t, r) => TypeOK'
  BY SMTT(300) DEF TypeOK, BeginAt

LEMMA CommitAtPresTypeOK == \A t \in Txn, c \in Ts : TypeOK /\ CommitAt(t, c) => TypeOK'
  BY SMTT(300) DEF TypeOK, CommitAt, WrittenKeys, NoWWConflict

LEMMA TypeOKStep == TypeOK /\ Next => TypeOK'
<1>. QED
  BY BeginAtPresTypeOK, CommitAtPresTypeOK DEF Next, TypeOK, Begin, Commit

LEMMA InitUnique == Init => UniqueCommits
  BY SMTT(300) DEF Init, UniqueCommits

(* The inline chain: proven-lemma facts instantiate where ASSUME and
   DEF-hypothesis facts do not, so the CommitAt preservation proofs run
   against the update equations stated INLINE (never DEF-unfolding the
   constructor into the obligation); CommitAtGivesFacts is the one
   projection from the action. *)
LEMMA CommitAtGivesFacts ==
  \A t \in Txn, c \in Ts :
    CommitAt(t, c) =>
      /\ txnStatus[t] = "active"
      /\ c > now
      /\ now' = c
      /\ commitTs'[t] = c
      /\ \A u \in Txn : u # t => commitTs'[u] = commitTs[u]
      /\ txnStatus'[t] = "committed"
      /\ \A u \in Txn : u # t => txnStatus'[u] = txnStatus[u]
      /\ \A u \in Txn, k \in Key : writes'[u][k] = NoVal
      /\ \A k \in Key, s \in Ts :
           version'[k][s] = IF k \in WrittenKeys(t) /\ s = c
                            THEN writes[t][k]
                            ELSE version[k][s]
      /\ readTs' = readTs
  BY DEF CommitAt, WrittenKeys

LEMMA CommitAtPresUnique ==
  \A t \in Txn, c \in Ts :
    UniqueCommits /\ CommitsLeNow /\ CommitAt(t, c) => UniqueCommits'
<1>. QED
  BY CommitAtGivesFacts DEF UniqueCommits, CommitsLeNow, WrittenKeys

LEMMA InitCommitsLeNow == Init => CommitsLeNow
  BY SMTT(300) DEF Init, CommitsLeNow

LEMMA CommitAtPresCommitsLeNow ==
  \A t \in Txn, c \in Ts : CommitsLeNow /\ CommitAt(t, c) => CommitsLeNow'
<1>. QED
  BY CommitAtGivesFacts DEF CommitsLeNow

LEMMA InitVersions == Init => VersionsAreCommits
  BY SMTT(300) DEF Init, VersionsAreCommits

LEMMA CommitAtPresVersions ==
  \A t \in Txn, c \in Ts :
    TypeOK /\ VersionsAreCommits /\ CommitAt(t, c) => VersionsAreCommits'
<1>. QED
  BY CommitAtGivesFacts DEF VersionsAreCommits, TypeOK, WrittenKeys

(* Step-level invariance for the full L0 invariant. *)
THEOREM ATxnOKStep == ATxnOK /\ Next => ATxnOK'
<1>1. TypeOK /\ Next => TypeOK' BY TypeOKStep
<1>2. \A t \in Txn, c \in Ts :
        UniqueCommits /\ CommitsLeNow /\ CommitAt(t, c) => UniqueCommits'
  BY CommitAtPresUnique
<1>3. \A t \in Txn, c \in Ts :
        VersionsAreCommits /\ CommitAt(t, c) => VersionsAreCommits'
  BY CommitAtPresVersions
<1>4. QED
  BY <1>1, <1>2, <1>3, CommitAtGivesFacts
     DEF ATxnOK, Next, TypeOK, Begin, BeginAt, Commit, Write, Abort, Read,
            SnapVal, WrittenKeys

THEOREM InitATxnOK == Init => ATxnOK
  BY InitTypeOK, InitUnique, InitCommitsLeNow, InitVersions DEF ATxnOK

(* Safety: the L0 invariant holds along all behaviors. *)
THEOREM Safety == Spec => []ATxnOK
<1>1. Init => ATxnOK BY InitATxnOK
<1>2. ATxnOK /\ [Next]_vars => ATxnOK'
  BY ATxnOKStep DEF ATxnOK, Next, vars
<1>3. QED BY <1>1, <1>2, PTL DEF Spec, Init, Next, ATxnOK
=============================================================================
