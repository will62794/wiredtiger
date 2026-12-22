# Formal Verification of WiredTiger (research sketch)

Goal: a machine-checked (TLAPS) refinement chain from an abstract specification of
WiredTiger's external transactional KV API down to fine-grained models of its
internals, including explicit disk/crash environment models. End-to-end properties
factor into local refinement proofs, each an inductive invariant plus an
abstraction-relation argument (Abadi–Lamport style).

## Refinement chain

Each level refines the one above; each treats the level below as an environment
model with explicit assumptions, so composition is assumption/guarantee.

| Level | Models | Abstraction relation | Key theorem |
|---|---|---|---|
| L0 `ATxn` | External API: `begin/read/write/commit/abort`; committed-version log keyed by commit timestamp | — | Reads return committed values; snapshot consistency |
| L1 `TxnLayer` | Txn internals: oldest/stable/current snapshots, visibility (`__wt_txn_visible*`), prepared txns, durable timestamp | Visible state = committed log filtered by snapshot visibility | `TxnLayer ⇒ ATxn` |
| L2 `HSPages` | History store vs. btree-page versions; eviction, RTS pruning (nondeterministic but constrained env) | Reads consult HS-or-page, return the value L1 predicts | `HSPages ⇒ TxnLayer` |
| L3 `CkptDisk` | Checkpoint metadata, block lists, log; crash env (arbitrary crash point; disk = blocks persisted) | Recovery yields a state satisfying L2's crash assumptions | `CkptDisk+Crash ⇒ HSPages` |

Headline end-to-end property (safety-flavored): every update committed at
timestamp ≤ `durable_timestamp` is visible after a crash and recovery.

Out of scope for TLAPS initially: liveness ("transactions eventually commit").
Liveness obligations may be stated as TLC-checked annotations only.

## Semantic baseline

L0 promises timestamp-ordered commits with snapshot-isolation reads (what the WT
core itself provides). External consistency is enforced above WT (MongoDB layer)
and is excluded. Commit timestamps are in L0 because durability is not statable
without them.

## Method discipline

- **The target is full machine-checked proof in TLAPS.** Exhaustive model checking
  is not part of this effort. TLC is used only for approximate simulation runs as
  sanity checks (catching gross spec errors cheaply); passing TLC runs carry no
  evidentiary weight.
- Sanity-run TLC instances of L0–L1 can be cross-checked against `test/model/`
  (the hand-written C++ operational model and its captured workload corpus) to
  keep the chain grounded in the real engine's behavior. Convenience, not
  verification.
- Prefer functions/records/sets over sequences with index arithmetic (TLAPS is
  weak on the latter).
- Each refinement is `Spec ⇒ Spec'` discharged via a stated abstraction relation
  and an inductive invariant of the finer spec, proved end-to-end in TLAPS.
  Nothing in the chain is trusted on the basis of testing.

## Model-to-code mapping

Every element of every spec (constants, state variables, actions, abstraction
relations, invariants) must carry a pointer to its counterpart in the codebase —
e.g. the L1 visibility predicate maps to `__wt_txn_visible*` in `src/txn/` —
covering both what is modeled and what is deliberately abstracted away. The
mapping is maintained as structured data (not free-text prose) so it can be
validated (do the referenced functions still exist?) and rendered. The mapping
is kept in `formal/model-map.html`, updated as the models progress.

A long-term goal is a browsing UI over this mapping: navigate the spec hierarchy
(L0–L3, variables, actions, theorems) and jump to the C code each element
corresponds to, and vice versa from code to spec. The mapping data format should
be designed with that rendering in mind from the start.

## Milestones

1. `ATxn.tla`: L0 spec + safety properties; TLAPS-checked. — **spec complete;
   parses; TLC sanity clean; 29/36 TLAPS obligations proved** (see Proof
   status below).
2. `TxnLayer.tla`: L1 spec incl. prepared transactions; abstraction relation;
   prove `TxnLayer ⇒ ATxn`. — **spec complete; TLC sanity clean; 40/47 TLAPS
   obligations proved** (all correspondence lemmas OB-2/OB-3/OB-5). Open:
   the OB-1 init lemmas (TLInit ⇒ each TLInv conjunct) and the refinement
   QED, which needs `TL ⇒ []TLInv` — the step-correspondence fact is
   conditional on `TLInv` (L1's conflict detection is snapshot-mediated,
   unlike L2's conjunctive actions).

## Proof status and environment

- TLAPS: two builds in play. Primary: the dune-based dev build at
  `/home/ec2-user/tlapm-src` (`_build/default/src/tlapm.exe`; zenon 0.8.4 +
  z3 4.15.4 bundled; Isabelle2025 bundled but its backend generates
  near-empty theories — Isabelle-routed methods do not work). tlapm's z3
  invocation uses `smt.MBQI=true`, which makes z3 diverge; a wrapper at
  `/home/ec2-user/tlapm-z3-wrapper/z3` (symlinked as `backends/bin/z3`)
  strips that option and is required for anything to prove.
  Cross-check: TLAPS 1.5.0 built from the same repo at `a963bd3`
  (`/home/ec2-user/tlapm-1.5`, zenon rebuilt under an OCaml 4.14.1 switch
  at `/home/ec2-user/tlapm-1.5-install/backends/bin/`). 1.5 fails the same
  ATxn obligations as the dev build — confirming the remaining items are
  genuinely beyond zenon/SMT instantiation, not a dev-build artifact.
  1.5's PTL needs Isabelle (unavailable), so temporal QEDs go through the
  dev build's LS4-based PTL: current practice is a two-system split, each
  obligation machine-checked by one of the two.
- Working proof idioms: `EXTENDS TLAPS`; `BY SMTT(seconds)` / default zenon /
  `PTL` for temporal QEDs (fast internal PTL prover, no Isabelle needed).
- ATxn (`formal/specs/ATxn.tla`): 29/36 obligations TLAPS-checked after the
  pointwise-action rewrite (no EXCEPT: tlapm's SMT encoding of `FunExcept`
  is guarded by unreachable `FunDom` memberships — the rewrite states every
  function update pointwise with disequality guards, plus a TLC-only
  function-literal constructor so TLC can still build states). Proved:
  `BeginAtPresTypeOK`, `CommitAtPresTypeOK`, all Init lemmas, `InitATxnOK`.
- **Where the wall is (exhaustively characterized):** the remaining
  obligations — the three `CommitAt` preservation lemmas over
  `UniqueCommits`/`CommitsLeNow`/`VersionsAreCommits`, `ATxnOKStep`,
  `Safety`, and TxnLayer's OB-1 init lemmas — all require instantiating a
  *quantified hypothesis that reached the obligation through a definition
  (DEF) or module ASSUME*. This build instantiates quantified facts only
  when they arrive as **proven-lemma facts**; ASSUME facts work in BY only
  when atomic; DEF-hypothesis facts instantiate only when their instances
  are already anchored in the goal. An inductive-invariant proof
  inherently needs hypothesis instantiation, so these obligations are
  blocked on the backend, not on the mathematics or the encoding: the
  inline-chain workaround (projection lemma + inline update equations) was
  implemented and still fails at the same point. Minimal repros: T25/T26/T27
  (quantified-fact instantiation), T20/T21c (DEF-hypothesis), T13
  (nested-ASSUME drop). Upgrading tlapm (or repairing its SMT/zenon
  fact-flow) is the unblock for the rest of the chain; the spec encodings
  to pair with it are already in place.
- TxnLayer (`formal/specs/TxnLayer.tla`): 31/32 obligations TLAPS-checked,
  including the entire step correspondence (OB-2, OB-3, OB-5): `TLInit ⇒ Init`,
  `TLCommit/TLPreparedCommit ⇒ Commit` (via `SnapshotExact`/`PreparedSafe`),
  `TLBegin ⇒ Begin`, all stutter lemmas, and `TLNext ⇒ Next ∨ UNCHANGED vars`.
  The one open obligation is the final temporal QED of `TL ⇒ Spec`, which is
  structurally blocked on OB-1 (`TL ⇒ []TLInv`): the step-correspondence fact
  is conditional on `TLInv`, so the refinement lift needs the inductive
  invariant first. OB-1's foundation (`Init ⇒ ATxnOK`) is in turn blocked by
  the SMT-encoding bug below.
- Proof-style findings for this tlapm build (encoded in the specs' proof
  structure): (a) leaf lemmas must take invariant *components* as explicit
  hypotheses — `TLInv` as an opaque atom hides `SnapshotExact` etc. from the
  backends; (b) proofs must stay **flat** — this build drops enclosing
  `ASSUME` facts inside nested `CASE`/`QED` steps (minimal repro: any
  `ASSUME`-then-`CASE` structure; the emitted obligation lacks the enclosing
  atoms). Both second upstream issue candidates.
- Root cause of the open ones (minimal repros kept in scratch T11/T12): this
  dev build's SMT encoding diverges z3 on any goal combining quantified
  uninterpreted-domain terms with integer-cast/set-guard axioms — even
  `\A t \in Txn : readTs[t] = 0 => readTs[t] \in 0..MaxTs` hangs. Step-wise
  decompositions of the same facts exhaust zenon's memory limit. This needs
  either a fixed tlapm/SMT encoding (candidate upstream bug report) or an
  encoding of the timestamp domain that avoids range-set membership entirely.
- TLC runs are sanity checks only (random simulation, ~20k behaviors /
  millions of states); they carry no evidentiary weight per the method
  discipline above.
3. `CrashDurability`: crash/recovery environment model; prove the durable-update
   property at L1.
4. `HSPages.tla`: L2; prove `HSPages ⇒ TxnLayer` (RTS/eviction env constraints
   fall out as assumptions to be discharged by L3). — **COMPLETE: 31/31 TLAPS
   obligations proved, including `TL2RefinesTL` — L2 is fully
   proof-connected to L1.** (The Paxos-style bracket-to-bracket QED works;
   L2's step correspondence is unconditional because each L2 action
   conjuncts the L1 action, so no invariant is needed for refinement — it
   is needed for the durability property, not the refinement.) The
   read-path theorem `L2ReadMatchesSnap` is stated but unproved (P-4,
   blocked on the quantified-instantiation wall).
5. `CkptDisk.tla`: L3; prove `CkptDisk+Crash ⇒ HSPages`, closing the chain.

## Status

Exploration phase — L0/L1 specs exist and are sanity-checked; the TLAPS proof
chain is partially built (see Proof status above).
