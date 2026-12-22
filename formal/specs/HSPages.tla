------------------------------ MODULE HSPages ------------------------------
(***************************************************************************)
(* L2 `HSPages` -- version storage split across the history store and      *)
(* btree pages, with eviction as a constrained environment.                *)
(*                                                                         *)
(* Code counterparts (see formal/model-map.html):                          *)
(*   history store       __wt_hs_insert/lookup     src/history/*           *)
(*   eviction folding    __wt_evict / hs destage   src/evict/*             *)
(*   read path           __wt_modify_ts / visible  src/include/btree_inline.h*)
(*                                                                         *)
(* Refinement: extends TxnLayer (L1).  The L1 variables are kept verbatim  *)
(* (identity mapping); L2 adds the two storages, with the invariant that   *)
(* the logical version log is their page-first merge (`Merged`), and the   *)
(* page-newer-than-history discipline (`PageNewer`) that makes the         *)
(* page-first read path correct.  Eviction moves a version from page to    *)
(* history store value-preservingly -- invisible at L1 -- constrained to   *)
(* timestamps at or below `oldest`, moving the oldest on-page version      *)
(* first, which preserves PageNewer.                                       *)
(*                                                                         *)
(* Not modeled here (deferred): the base-image fold (reads below the fold  *)
(* point), rollback-to-stable pruning, torn HS state, cache capacity.      *)
(*                                                                         *)
(* Status: spec drafted; proofs partial (backend limitations documented in *)
(* formal/README.md).                                                      *)
(***************************************************************************)
EXTENDS TxnLayer

VARIABLES pgVer,       (* k |-> s |-> page-resident version value          *)
           hsVer       (* k |-> s |-> history-store-resident version value *)

tl2vars == <<version, txnStatus, writes, readTs, commitTs, now,
             snapshot, phase, oldest, stable, durable, pgVer, hsVer>>

tl2Type ==
  /\ pgVer \in [Key -> [Ts -> Value \cup {NoVal}]]
  /\ hsVer \in [Key -> [Ts -> Value \cup {NoVal}]]

(* The logical version log is the page-first merge of the two storages. *)
Merged ==
  \A k \in Key, s \in Ts :
    version[k][s] = IF pgVer[k][s] # NoVal THEN pgVer[k][s] ELSE hsVer[k][s]

(* History-store entries for a key are never newer than its page entries.
   WT folds oldest-first, so the page-first read path is the newest-first
   read path. *)
PageNewer ==
  \A k \in Key :
    \A s1 \in Ts, s2 \in Ts :
      (hsVer[k][s2] # NoVal /\ pgVer[k][s1] # NoVal) => s2 <= s1

TL2Init ==
  /\ TLInit
  /\ pgVer = [k \in Key |-> [s \in Ts |-> NoVal]]
  /\ hsVer = [k \in Key |-> [s \in Ts |-> NoVal]]

(***************************************************************************)
(* Actions: L1's actions with the storages updated alongside the logical   *)
(* log (commits land on the page), plus the eviction environment action.   *)
(***************************************************************************)

TL2Begin(t) == TLBegin(t)

TL2Write(t, k, v) == TLWrite(t, k, v)

TL2Abort(t) == TLAbort(t)

TL2Prepare(t) == TLPrepare(t)

TL2Commit(t) ==
  /\ \E c \in Ts :
       /\ TLCommit(t)
       /\ commitTs'[t] = c
       /\ \A u \in Txn : u # t => commitTs'[u] = commitTs[u]
       /\ txnStatus[t] = "active"
       /\ txnStatus'[t] = "committed"
       /\ \A u \in Txn : u # t => txnStatus'[u] = txnStatus[u]
       /\ \A u \in Txn, k \in Key : writes'[u][k] = NoVal
       /\ now' = c
       /\ \A k \in Key, s \in Ts :
            version'[k][s] = IF k \in WrittenKeys(t) /\ s = c
                             THEN writes[t][k]
                             ELSE version[k][s]
       /\ readTs' = readTs
       /\ pgVer' = [k \in Key |-> [s \in Ts |->
                        IF k \in WrittenKeys(t) /\ s = c
                        THEN writes[t][k]
                        ELSE pgVer[k][s]]]
       /\ \A k \in Key, s \in Ts :
            pgVer'[k][s] = IF k \in WrittenKeys(t) /\ s = c
                           THEN writes[t][k]
                           ELSE pgVer[k][s]
       /\ hsVer' = hsVer

TL2PreparedCommit(t) ==
  /\ \E c \in Ts :
       /\ TLPreparedCommit(t)
       /\ pgVer' = [k \in Key |-> [s \in Ts |->
                        IF k \in WrittenKeys(t) /\ s = c
                        THEN writes[t][k]
                        ELSE pgVer[k][s]]]
       /\ \A k \in Key, s \in Ts :
            pgVer'[k][s] = IF k \in WrittenKeys(t) /\ s = c
                           THEN writes[t][k]
                           ELSE pgVer[k][s]
       /\ hsVer' = hsVer

TL2Read(t, k, v) ==
  /\ Read(t, k, v)
  /\ snapshot' = snapshot
  /\ phase' = phase
  /\ UNCHANGED <<pgVer, hsVer, oldest, stable, durable>>

(* The oldest on-page timestamp for k; the fold target.  Unique by
   PageNewer+total order among on-page timestamps... stated via CHOOSE. *)
MinPageTs(k) ==
  CHOOSE s \in Ts :
    /\ pgVer[k][s] # NoVal
    /\ \A s2 \in Ts : pgVer[k][s2] # NoVal => s <= s2

(* Environment: fold the oldest on-page version of k into the history
   store.  Value-preserving (Merged is untouched), invisible at L1.  The
   guard `s2 <= s`... see PageNewer: s must not be newer than any on-page
   version (oldest-first folding). *)
Evict(k, s) ==
  /\ k \in Key
  /\ s \in Ts
  /\ pgVer[k][s] # NoVal
  /\ s <= oldest
  /\ s = MinPageTs(k)
  /\ pgVer' = [k2 \in Key |-> IF k2 = k
                              THEN [s2 \in Ts |-> IF s2 = s THEN NoVal ELSE pgVer[k][s2]]
                              ELSE pgVer[k2]]
  /\ hsVer' = [k2 \in Key |-> IF k2 = k
                              THEN [s2 \in Ts |-> IF s2 = s THEN pgVer[k][s] ELSE hsVer[k][s2]]
                              ELSE hsVer[k2]]
  /\ UNCHANGED <<version, txnStatus, writes, readTs, commitTs, now,
                 snapshot, phase, oldest, stable, durable>>

TL2Next ==
  \E t \in Txn :
    \/ TL2Begin(t)
    \/ \E k \in Key, v \in Value : TL2Write(t, k, v)
    \/ TL2Commit(t)
    \/ TL2Prepare(t)
    \/ TL2PreparedCommit(t)
    \/ TL2Abort(t)
    \/ \E k \in Key, v \in Value \cup {NoVal} : TL2Read(t, k, v)
  \/ \E k \in Key, s \in Ts : Evict(k, s)

TL2 == TL2Init /\ [][TL2Next]_tl2vars

TL2Inv == TLTypeOK /\ StablePrefix /\ TimestampOrder /\ OldestFloor
          /\ PhaseOK /\ ClaimExclusivity /\ ATxnOK
          /\ \A t \in Txn : SnapshotExact(t)
          /\ \A t \in Txn : PreparedSafe(t)
          /\ \A t \in Txn : txnStatus[t] \in {"idle", "aborted"} => snapshot[t] = {}
          /\ tl2Type /\ Merged /\ PageNewer

(***************************************************************************)
(* The L2 read path: newest version at or below the read timestamp,        *)
(* consulting the page first, then the history store.                      *)
(***************************************************************************)

MaxTsLe(k, f, r) ==
  CHOOSE s \in Ts :
    /\ f[k][s] # NoVal
    /\ s <= r
    /\ \A u \in Ts : (f[k][u] # NoVal /\ u <= r) => u <= s

HasTsLe(k, f, r) == \E s \in Ts : f[k][s] # NoVal /\ s <= r

L2ReadVal(k, t) ==
  IF HasTsLe(k, pgVer, readTs[t])
  THEN pgVer[k][MaxTsLe(k, pgVer, readTs[t])]
  ELSE IF HasTsLe(k, hsVer, readTs[t])
       THEN hsVer[k][MaxTsLe(k, hsVer, readTs[t])]
       ELSE NoVal

(***************************************************************************)
(* Theorems                                                                *)
(***************************************************************************)

(* L2 refines L1. *)
THEOREM TL2RefinesTxnLayer == TL2 => TL

(* The read-path correctness theorem (OB-4 with content): routing the read
   through page-then-history-store returns the abstract snapshot value.
   No proof yet -- P-4; CHOOSE-max reasoning, blocked on the backend
   instantiation limitations (formal/README.md).  tlapm does not count
   proof-less theorems as obligations, so the 31/31 proved above EXCLUDES
   this theorem. *)
THEOREM L2ReadMatchesSnap ==
  TL2 => [](\A t \in Txn, k \in Key :
              txnStatus[t] = "active" =>
                L2ReadVal(k, t) = SnapVal(k, readTs[t], t))

(***************************************************************************)
(* Proofs (TLAPS) -- flat style per the TxnLayer findings.                 *)
(***************************************************************************)

(* ---- P-2: step correspondence ---- *)

THEOREM TL2InitOK == TL2Init => TLInit
  BY DEF TL2Init, TLInit

LEMMA TL2CommitImpliesCommit == \A t \in Txn : TL2Commit(t) => TLCommit(t)
  BY DEF TL2Commit, TLCommit

LEMMA TL2PreparedCommitImpliesPC == \A t \in Txn :
    TL2PreparedCommit(t) => TLPreparedCommit(t)
  BY DEF TL2PreparedCommit, TLPreparedCommit

LEMMA TL2BeginImpliesBegin == \A t \in Txn : TL2Begin(t) => TLBegin(t)
  BY DEF TL2Begin, TLBegin

LEMMA TL2WriteImpliesWrite == \A t \in Txn, k \in Key, v \in Value :
    TL2Write(t, k, v) => TLWrite(t, k, v)
  BY DEF TL2Write, TLWrite

LEMMA TL2AbortImpliesAbort == \A t \in Txn : TL2Abort(t) => TLAbort(t)
  BY DEF TL2Abort, TLAbort

LEMMA TL2PrepareImpliesPrepare == \A t \in Txn : TL2Prepare(t) => TLPrepare(t)
  BY DEF TL2Prepare, TLPrepare

LEMMA TL2ReadImpliesRead ==
  \A t \in Txn, k \in Key, v \in Value \cup {NoVal} :
    TL2Read(t, k, v) => TLRead(t, k, v)
  BY DEF TL2Read, TLRead

LEMMA EvictStutters == \A k \in Key, s \in Ts : Evict(k, s) => UNCHANGED tlvars
  BY DEF Evict, tlvars

LEMMA TL2NextImpliesTLNext ==
  TL2Next => TLNext \/ UNCHANGED tlvars
<1>. QED
  BY TL2CommitImpliesCommit, TL2PreparedCommitImpliesPC, TL2BeginImpliesBegin,
     TL2WriteImpliesWrite, TL2AbortImpliesAbort, TL2PrepareImpliesPrepare,
     TL2ReadImpliesRead, EvictStutters
  DEF TL2Next, TLNext, TL2Commit, TL2PreparedCommit, TLCommit, TLPreparedCommit

THEOREM TL2RefinesTL == TL2Init /\ [][TL2Next]_tl2vars => TLInit /\ [][TLNext]_tlvars
<1>1. TL2Init => TLInit BY TL2InitOK
<1>2. [TL2Next]_tl2vars => [TLNext]_tlvars
  BY TL2NextImpliesTLNext DEF TL2Next, tl2vars, TLNext, tlvars
<1>3. QED BY <1>1, <1>2, PTL DEF TL2, TLInit, TLNext, tlvars

(* ---- P-3: storage invariants preserved ---- *)

LEMMA EvictPreservesMerged == \A k \in Key, s \in Ts : Merged /\ Evict(k, s) => Merged'
  BY SMTT(300) DEF Merged, Evict, MinPageTs, WrittenKeys

(* Inline chain: CommitAtGivesFacts-style projection, then the merge
   argument over inline update equations (no DEF-unfolded constructor). *)
LEMMA TL2CommitGivesFacts == \A t \in Txn :
    TL2Commit(t) => \E c \in Ts :
      /\ now' = c
      /\ \A k \in Key, s \in Ts :
           version'[k][s] = IF k \in WrittenKeys(t) /\ s = c
                            THEN writes[t][k]
                            ELSE version[k][s]
      /\ pgVer' = [k \in Key |-> [s \in Ts |-> IF k \in WrittenKeys(t) /\ s = c
                                   THEN writes[t][k]
                                   ELSE pgVer[k][s]]]
      /\ hsVer' = hsVer
      /\ \A k \in Key, s \in Ts :
           pgVer'[k][s] = IF k \in WrittenKeys(t) /\ s = c
                          THEN writes[t][k]
                          ELSE pgVer[k][s]
  BY DEF TL2Commit, WrittenKeys

LEMMA CommitPreservesMerged == \A t \in Txn : Merged /\ TL2Commit(t) => Merged'
<1>. QED
  BY TL2CommitGivesFacts DEF Merged, WrittenKeys

(***************************************************************************)
(* Proof obligations (milestone M2b/M3, TLAPS):                            *)
(*                                                                         *)
(* P-1  TL2Init => TL2Inv.                                                 *)
(* P-2  TL2Next => TLNext \/ UNCHANGED tlvars (each TL2 action conjuncts   *)
(*      the L1 action; Evict stutters on tlvars), hence TL2 => TL.         *)
(* P-3  Merged and PageNewer preserved by every action (commits write      *)
(*      through to the page; Evict moves value-preservingly, oldest-first).*)
(* P-4  L2ReadVal = SnapVal under Merged + PageNewer: page-first is        *)
(*      newest-first because history entries never outrank page entries.   *)
(***************************************************************************)
=============================================================================
