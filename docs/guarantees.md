# What Weir guarantees, and on what evidence

Weir's safety claim is that a program `weir check` accepts never makes the reference interpreter's run-time monitors fire (CONTRIBUTING.md invariant 2; docs/core.md §4 lists the monitors, §8 why accepted programs do not trip them). This page says, per monitor, whether that is proved, tested or only stated, and then what no monitor watches at all. It collects what model/README.md, docs/core.md §8 and §9, docs/design.md §11 and docs/roadmap.md "Known issues" say; read those for the detail. An unverified reading is marked `[INFERENCE]`.

## Evidence classes

Strongest first. A row names every class that applies, and how far it reaches.

- **proved**: a Lean theorem covers the monitor. Every soundness theorem has the conclusion `NeverStuck p` (model/KW/Soundness/Defs.lean): no reachable state of the model's machine is stuck, and a stuck state is exactly a monitor's violation (model/README.md "What is proved"), so a theorem speaks about a monitor only where its fragment's programs can reach that monitor's state; a run of the machine that ends ill-formed or inconclusive is not stuck, and no theorem excludes one. A row names the theorem, its fragment (W₂ ⊂ W₃ ⊂ W₄, or WR; core.md §9 *Sub-fragment*, model/README.md) and whether it is about `check₂`, the model's simpler second checker, only, or reaches `KW.check`, the model's transcription of `weir check`. Only `theorem kw_check_sound` (W₂) and `theorem kw_check_sound_W3` (W₂ ∪ W₃, under the side conditions model/README.md lists) reach `KW.check`; no theorem is about `weir check` itself.
- **model-diffed**: inside Kernel W, `just model-diff` runs every corpus case of model/inside.txt through both `KW.check` and `weir check`, and the Lean machine's run against the interpreter's, and fails on any difference in verdict, (rule, line) set or run result (core.md §9 *Differential test*); `just model-gen-diff` and `just model-frag-diff` do the same over generated programs (docs/commands.md "The Lean model"). The table counts the monitor's reject cases inside the fragment. Kernel W has no element ranges (model/KW/Check.lean), so a hole in the routes by which the checker lends a range of an array's elements (`lend_elements`) is outside every model-diff and theorem.
- **monitored**: the interpreter checks the monitor on every run: each corpus reject case with an `//~ UNCHECKED violation <monitor>` line is run without the checker and must reach that violation (CONTRIBUTING.md invariant 1, tests/corpus.rs), and every accepted program of the generator sweeps (`cargo test --release --test generate`), the mutation fuzzer (`just mutate`, tests/mutate.rs), the AFL targets (`just fuzz`), the route matrices (`just matrices`) and the scripted hunts must run without a violation (docs/commands.md). The table counts the reject cases carrying the monitor's `UNCHECKED` line. Tests find a broken invariant, never its absence (design.md §11).
- **rules only**: shapes the monitor does not see, so nothing but the checker's rules keeps them out: each §8 entry's stated gaps (`[GAP]`, what it says it does not observe) and docs/roadmap.md "Known issues". A monitor with no such shape says so.

## The numbers

Every number on this page is in this block, computed by `python3 scripts/guarantees.py --write` from docs/core.md §8, tests/corpus, model/inside.txt, model/KW/Semantics.lean and the theorems the rows below cite; `just harness lint` fails when it is stale, when a cited theorem is not a `theorem` under model/KW, or when a monitor of §8 has no row.

<!-- guarantees.py: begin generated block; edit scripts/guarantees.py, then run it with --write -->

| § | monitor | reject cases with its `UNCHECKED` line (*monitored*) | of them inside Kernel W (*model-diffed*) | in the Lean machine | theorems the row cites, each found under model/KW |
|---|---|---|---|---|---|
| 8.1 | `region-liveness` | 137 | 44 | yes | none |
| 8.2 | `object-liveness` | 266 | 83 | yes | `w2_sound`, `kw_check_sound`, `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.3 | `linear` | 134 | 55 | yes | `w2_sound`, `kw_check_sound`, `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.4 | `explicit-drop` | 89 | 31 | yes | `w2_sound`, `kw_check_sound`, `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.5 | `resume` | 23 | 14 | yes | `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.6 | `cleanup-escape` | 45 | 20 | yes | `w2_sound`, `kw_check_sound`, `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.7 | `terminal-return` | 13 | 6 | yes | `w2_sound`, `kw_check_sound`, `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.8 | `foreign-unwind` | 15 | 0 | no | none |
| 8.9 | `receiver-loan` | 173 | 76 | yes | `w2_sound`, `kw_check_sound`, `w3_sound`, `kw_check_sound_W3`, `wf_step_loan`, `w4_sound` |
| 8.10 | `borrow-liveness` | 281 | 118 | yes | `w2_sound`, `kw_check_sound`, `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.11 | `cont-capture` | 38 | 8 | yes | `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.12 | `migration` | 201 | 0 | no | none |
| 8.14 | `ambient` | 152 | 35 | yes | `w2_sound`, `kw_check_sound`, `w3_sound`, `kw_check_sound_W3`, `w4_sound` |
| 8.16 | `data-race` | 245 | 0 | no | none |
| 8.17 | `generation` | 5 | 4 | yes | none |
| 8.18 | `shape` | 85 | 48 | yes | `w4_sound` |
| 8.19 | `fact` | 175 | 0 | no | none |
| 8.20 | `raw` | 94 | 0 | no | none |
| 8.21 | `lock-thread` | 4 | 0 | no | none |
| 8.22 | `effect-row` | 204 | 0 | no | none |
| 8.23 | `frozen-referent` | 442 | 192 | yes | `w4_sound` |
| 8.24 | `noalias` | 65 | 7 | yes | `w4_sound` |
| 8.25 | `region-identity` | 70 | 9 | no | none |

Corpus: 6997 cases, 4362 of them reject cases; 2956 reject cases carry an `UNCHECKED violation` line. Kernel W (model/inside.txt): 1544 cases, 1010 of them reject cases, 750 with an `UNCHECKED violation` line; 342 surface programs, model-diffed through their Core W elaboration. Monitors of core.md §8: 23; in the Lean machine: 15.

<!-- guarantees.py: end generated block -->

## Run-time monitors

One row per monitor of core.md §8 (8.0 is the checker's state and 8.15 a case backlog, not monitors). *Rules* are the entry's "Carried by" line, shortened to the rules.

### 8.1 region-liveness

- **Property.** Memory in an arena, pool or other region is never used after the region is released, and a region is never released while a box in it is still owned.
- **Rules.** R-Owner, R-Escape, R-Home, R-With, R-RegionRef, R-Forget, W-ExplicitDrop, W-Name (core.md §8.1).
- **proved:** no. Boxes and arena owners are Kernel WR, whose soundness claim `WRSound` (model/KW/Soundness/WRClaim.lean) is stated and not proved; tracked arenas and pools are in `KW.check` and the machine with no theorem (model/README.md "What is not proved").
- **model-diffed:** the cases inside Kernel W (table); the machine has the monitor.
- **monitored:** yes (table).
- **rules only:** none stated: §8.1 has no `[GAP]`.

### 8.2 object-liveness

- **Property.** No value is used after it was destroyed or moved out, and no borrow outlives the handler state it points into.
- **Rules.** W-Move, W-GuardMoved, R-Escape, R-RegionRef, R-DropRow, W-Name, W-Type, W-ClosureBorrow, R-Owner, and §3.2's `finally` (core.md §8.2).
- **proved:** on W₂ by `theorem w2_sound` (`check₂` only) and `theorem kw_check_sound` (reaches `KW.check`), on W₂ ∪ W₃ by `theorem w3_sound` (`check₂`) and `theorem kw_check_sound_W3` (`KW.check`): `CellReal`'s owned-has-value field and `ObjInv` (core.md §9, "The §8 invariants"). On W₄, with borrows, handler state and struct fields as data (literals, copy field reads, destruction reaching fields; not drop glue on a struct with fields), by `theorem w4_sound`, about `check₂` only; `KW.check`'s refinement on W₄ is in progress and has no fields (model/README.md).
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** none stated: §8.2's `[GAP]`s are closed (decisions 111, 124).

### 8.3 linear

- **Property.** A `linear` value (a linear struct, a queue, a continuation's holder) is always consumed: never dropped at a scope end, by an unwind, an overwrite or a handler's end.
- **Rules.** R-Linear, R-Edge, R-OnAbort, R-With, R-Kinds, R-Conform, W-GuardMoved, W-Move, W-FieldLoop (core.md §8.3).
- **proved:** on W₂ by `theorem w2_sound` (`check₂`) and `theorem kw_check_sound` (`KW.check`); on W₂ ∪ W₃ by `theorem w3_sound` and `theorem kw_check_sound_W3` (`KW.check`); on W₄ by `theorem w4_sound` (`check₂` only). `CellReal`, `KTy` and `UTy` carry it (core.md §9, "The §8 invariants").
- **model-diffed:** yes (table).
- **monitored:** yes (table). The monitor never fires on a `Halt` (core.md §8.3).
- **rules only:** a canonical consumer that receives a boxed linear value as its contents may `discard` it, so the box's `free` never runs; neither checker nor monitor sees that storage (core.md §8.3 `[GAP]`, A-onabort-boxed; "needs a decision").

### 8.4 explicit-drop

- **Property.** A value with a destructor, a box or an unreleased owner is destroyed explicitly, never silently dropped or given up.
- **Rules.** W-ExplicitDrop, R-Edge, R-With, R-Linear, R-Forget, R-NeedsDrop, R-Kinds, W-Move, W-FieldLoop (core.md §8.4).
- **proved:** as linear (core.md §9 pairs §8.3 and §8.4): `theorem w2_sound`, `theorem kw_check_sound` (`KW.check`, W₂), `theorem w3_sound`, `theorem kw_check_sound_W3` (`KW.check`, W₂ ∪ W₃), `theorem w4_sound` (`check₂`, W₄, where destroying a struct destroys its fields; glue on a struct with fields is outside it).
- **model-diffed:** yes (table).
- **monitored:** yes (table). At a frame exit the monitor tests the top object only (core.md §8.4 *Observes*).
- **rules only:** the §8.3 canonical-consumer shape (core.md §8.4 `[GAP]`). Not kept out at all: an arena held in a struct, enum or array dropped whole is handed back to its backing by neither the interpreter nor native code, a leak (docs/roadmap.md "Known issues").

### 8.5 resume

- **Property.** A continuation is resumed or cancelled exactly once, and a non-empty queue of them is never given up.
- **Rules.** R-Linear, R-ContCapture, R-Clause, R-Conform, R-Kinds, R-Forget, R-RegionRef, R-With, R-OnAbort, R-Edge, W-Move (core.md §8.5).
- **proved:** on W₂ ∪ W₃ by `theorem w3_sound` (`check₂`) and `theorem kw_check_sound_W3` (`KW.check`, under `W3.ContSyn` and `W3.CancelLive`, which exclude programs `weir check` accepts: a continuation moved like a value, a `cancel` after code of type `!`; model/README.md); on W₄ by `theorem w4_sound` (`check₂` only). Vacuous on W₂, which makes no continuation (core.md §9).
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** none stated (core.md §8.5 `[GAP]`s: none).

### 8.6 cleanup-escape

- **Property.** Cleanup code (an `on_abort` guard, `finally`, a destructor, a box's free) never itself throws or aborts out.
- **Rules.** R-OnAbort, R-DropRow, R-CleanupPanic, R-Canonical, R-Conform, R-With, R-Envelope, R-ContCapture, W-FnValue, W-Abort (core.md §8.6).
- **proved:** `KTy`'s and `UTy`'s cleanup conditions (core.md §9) under `theorem w2_sound`, `theorem kw_check_sound` (`KW.check`, W₂), `theorem w3_sound`, `theorem kw_check_sound_W3` (`KW.check`, W₂ ∪ W₃) and `theorem w4_sound` (`check₂`, W₄). Canonical consumers are outside every proved fragment (core.md §9: they "come with struct attributes").
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** none stated (core.md §8.6 `[GAP]`s: none since decision 111).

### 8.7 terminal-return

- **Property.** A `terminal` handler clause never returns or unwinds.
- **Rules.** R-Conform, R-Perform, R-Clause, R-NoAmbient, R-Unseen, R-Terminal, W-Abort, W-Cont, W-Type (core.md §8.7).
- **proved:** `KTy`'s `terminal` arm (core.md §9) under `theorem w2_sound`, `theorem kw_check_sound` (`KW.check`, W₂), `theorem w3_sound`, `theorem kw_check_sound_W3` (`KW.check`, W₂ ∪ W₃), `theorem w4_sound` (`check₂`, W₄).
- **model-diffed:** yes (table).
- **monitored:** yes (table). Non-termination is inconclusive, not a violation (core.md §8.7 *Observes*), so a `terminal` clause that loops forever is held to terminate by the rules alone.
- **rules only:** none stated (core.md §8.7 `[GAP]`s closed).

### 8.8 foreign-unwind

- **Property.** No abort or throw unwinds through a C function's frame, and no suspension captures one.
- **Rules.** R-FFI-Unwind, R-Envelope, R-Perform, R-Spawn, W-FnValue, R-ContCapture, W-Abort, R-Bound (core.md §8.8).
- **proved:** no; externs are outside Kernel W (core.md §9 *Fragment*) [INFERENCE: §9 lists no `extern` among the fragment's items].
- **model-diffed:** no: the machine has no such monitor (table).
- **monitored:** yes (table).
- **rules only:** none stated (core.md §8.8: none since decision 111).

### 8.9 receiver-loan

- **Property.** A handler with exclusive state is never re-entered while one of its clauses runs, and no borrow of its state is used after another of its clauses ran.
- **Rules.** R-Loan, R-Perform, R-Envelope, R-NoReentry, R-Escape, R-Canon, R-Unseen (core.md §8.9).
- **proved:** the loan flag only on W₂ and W₃ (`LoanInv`; W₂ has no handler state; core.md §9): `theorem w2_sound`, `theorem kw_check_sound` (`KW.check`), `theorem w3_sound`, `theorem kw_check_sound_W3` (`KW.check`). With handler state and borrows of it, on W₄ by `theorem wf_step_loan` and `theorem w4_sound`, about `check₂` only (docs/status.md "Proofs": the handler-state monitors).
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** a child spawned from a callback parameter enters, as far as the checker knows, only the spawn capability (no witness; core.md §8.9 `[GAP]`); a borrow reaching through more instances' states than the monitor follows is checked by no monitor (core.md §8.9 *Observes*, docs/roadmap.md "Known issues").

### 8.10 borrow-liveness

- **Property.** No borrow is used after the local or frame it points into has gone out of scope.
- **Rules.** R-Escape, R-Store, R-HandOut, R-Loan, R-Clause, R-Owner, R-Spawn, R-With, R-Canon, W-ClosureBorrow, W-FnValue, W-FieldLoop, W-Type (core.md §8.10).
- **proved:** on W₂ only a frame's own cells, W₂ having no borrows (`CellReal.live`, `EnvOK`; core.md §9): `theorem w2_sound`, `theorem kw_check_sound` (`KW.check`), `theorem w3_sound`, `theorem kw_check_sound_W3` (`KW.check`). With borrows of locals and borrow parameters, on W₄ by `theorem w4_sound`, about `check₂` only; `&mut` operands, parameters, results and fields are outside every proved fragment (docs/status.md "Proofs").
- **model-diffed:** yes (table).
- **monitored:** yes (table). A borrow through a box or `Ref` names the object, object-liveness's (core.md §8.10).
- **rules only:** none stated: §8.10's `[GAP]`s are closed (decisions 111, 664, 3664); its main risk is structured exits, which its weak point WP3 pins with cases.

### 8.11 cont-capture

- **Property.** A resumed continuation never reads a frame that ended while it was suspended.
- **Rules.** R-ContCapture, R-With (core.md §8.11).
- **proved:** on W₃ (continuation typing of a suspended clause's frame, the `resumeRet` bridge; core.md §9): `theorem w3_sound` (`check₂`), `theorem kw_check_sound_W3` (`KW.check`, under its side conditions), and on W₄ `theorem w4_sound` (`check₂` only). Vacuous on W₂.
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** none stated (core.md §8.11: none since decision 111).

### 8.12 migration

- **Property.** State that may not cross threads (an `Rc`, an `affine` object, an exclusive handler) is never used from a thread other than the one that made it.
- **Rules.** R-Migrate, R-ShareCap, R-Spawn, R-Envelope, R-Edge(S), R-Call, R-Unseen, R-Par, R-Bound, R-RegionRef, R-Canon, R-Dyn (core.md §8.12).
- **proved:** no; migration and spawning are not modelled (model/README.md).
- **model-diffed:** no (table).
- **monitored:** yes (table).
- **rules only:** what a clause's handler fields borrow, read after a migration (no witness); region storage has no thread tag, so region objects have no migration witness [INFERENCE, core.md §8.12 WP5].

### 8.14 ambient

- **Property.** No operation runs on a handler that has ended, no suspension or abort lacks a handler to reach, and every destructor finds the capabilities it needs.
- **Rules.** R-Escape, R-HandOut, R-Owner, R-Conform, R-NoReentry, R-DropRow, R-Home, R-OnAbort, R-Canonical, R-PanicSite, R-Par, R-Spawn, R-Canon, W-Cap, W-FnValue, W-ExplicitDrop, W-Root, W-Type (core.md §8.14).
- **proved:** "in full for W₂" (`AmbientInv`, core.md §9): `theorem w2_sound`, `theorem kw_check_sound` (`KW.check`); on W₂ ∪ W₃ `theorem w3_sound`, `theorem kw_check_sound_W3` (`KW.check`); on W₄ `theorem w4_sound` (`check₂` only).
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** `drop_row_in` cuts recursion by struct name, not name and home; unreachable where struct fields name no region but `home` and `heap` [INFERENCE, core.md §8.14 `[GAP]`].

### 8.16 data-race

- **Property.** No two threads or strands access one location without ordering, at least one of them writing.
- **Rules.** R-Loan, R-Spawn, R-SharedState, R-ShareCap, R-Par, R-Held, R-Device, R-Migrate, R-ContCapture, R-TypeBound, W-FieldLoop, W-Type (core.md §8.16).
- **proved:** no; nothing in the model speaks about concurrency (model/README.md).
- **model-diffed:** no (table).
- **monitored:** yes (table), on the thread orders `weir explore` takes; `par` races only on explored paths, within its preemption bound (core.md §8.16).
- **rules only:** accesses before the first fork, a whole-object read through a box, a cell's death at scope end (core.md §8.16 `[GAP]`); orders weaker than sequential consistency allows beyond what `weir explore --weak` reaches (below).

### 8.17 generation

- **Property.** A stale pool handle is never used where no `Panic` capability checks it.
- **Rules.** R-GenCheck, W-Type, W-Cap, R-Owner, R-Edge, R-Escape (core.md §8.17).
- **proved:** no; tracked arenas and pools are in `KW.check` and the machine with no theorem (model/README.md).
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** none (core.md §8.17 `[GAP]`s: none).

### 8.18 shape

- **Property.** A borrow into an enum's payload is never used after the enum was overwritten with another variant.
- **Rules.** R-ShapeStable, R-Escape, W-FieldLoop, W-Type (core.md §8.18).
- **proved:** `theorem w4_sound` (`check₂` only) excludes every stuck state of the machine, this one's included, on W₄, which admits `match &p` and assignment [INFERENCE: core.md §9 names no shape conjunct of `WfState`].
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** none for soundness: §8.18's `[GAP]`s are precision (storage is per node) and a payload borrow that cannot leave its code unit.

### 8.19 fact

- **Property.** An arithmetic or index operation the checker proved in range never overflows, divides by zero or indexes out of bounds.
- **Rules.** R-OverflowFact, R-EntryFact (core.md §8.19).
- **proved:** no theorem; `src/check/laws/fact_model.rs` checks the fact solver against a brute-force model (soundness of every entailment) (core.md §8.19).
- **model-diffed:** no (table).
- **monitored:** yes (table).
- **rules only:** none known (core.md §8.19).

### 8.20 raw

- **Property.** `unsafe` code keeps the obligations of systems.md §3.8 (no out-of-bounds or dangling raw access, unique `&mut`s it makes, storage leases kept).
- **Rules.** R-UnsafeScope, R-Owner (core.md §8.20).
- **proved:** no; by design decision 65 no Kernel W lemma covers `unsafe` internals.
- **model-diffed:** no (table).
- **monitored:** yes (table). On a program with no `unsafe` block a violation is a checker bug (an array view used after its storage ended goes through std's `unsafe` and still is one); on a program with `unsafe` it is a bug in that code (CONTRIBUTING.md invariant 2).
- **rules only:** the monitor is the only check of `unsafe` code besides hand review (design decision 65); what it does not observe is in the second table.

### 8.21 lock-thread

- **Property.** A mutex is released on the thread that took it.
- **Rules.** R-Envelope (R-LockEnvelope), R-NoReentry (core.md §8.21).
- **proved:** no; locks are concurrency, not modelled.
- **model-diffed:** no (table).
- **monitored:** yes (table).
- **rules only:** a deadlock is inconclusive, never a violation, so a callback whose scheduling point lets another task lock the mutex again on its thread has no monitor (core.md §8.21).

### 8.22 effect-row

- **Property.** Code under an effect limit (`realtime`, a user alias, a `within` block, a callback's envelope) performs nothing the limit excludes.
- **Rules.** R-Residual, R-BoundSupply, R-NoAmbient, R-GroundCharge, R-Owner, R-FrameAlloc, R-Bound, R-Envelope, R-Dyn, R-Canon, R-Conform (core.md §8.22).
- **proved:** no; limits and rows are not modelled (model/README.md), and the extent theorem is open (docs/research/effect-bounds.md §4.3).
- **model-diffed:** no (table).
- **monitored:** yes (table).
- **rules only:** divergence; R-Bound's `row {…}` component and a `pub fn`'s committed entry where no limit holds the call; the bound row a `dyn` type writes on its own capability parameters; a closure reaching a `fn(…) within B` slot no binding site types; an instance made inside the extent by another thread; a user backing's clauses for a frame only native layout makes; the edges of a cancel's unwind, a structured exit leaving a resumed body and a pause (core.md §8.22 "Not observed"; docs/roadmap.md "Known issues": trait rows, `pub` rows under no alias).

### 8.23 frozen-referent

- **Property.** What a shared borrow points to does not change while the borrow is in use.
- **Rules.** R-Loan (*Exclusivity*), W-Type clause 15, R-Footprint, R-Store (core.md §8.23).
- **proved:** `FrozenOK` is a conjunct of `WfState` (core.md §9 *Proofs*), so on W₄ `theorem w4_sound` covers it, about `check₂` only; W₂ has no borrows (core.md §9), nor W₃, which adds suspending clauses to it [INFERENCE: core.md §9 *Next*, `wf_step_suspend`]. One stuck state differs from the interpreter's: the machine stamps a reborrow fresh where the interpreter gives it its parent's stamp (docs/status.md "Proofs", decision 9351).
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** a handle's own storage (handler state, an `Rc`'s contents, an `alloc_ref` cell, a pool node) and views made past one, by design, left to receiver-loan, generation and object-liveness; a `shared` handler's own state; a closure handed to a callee beside an `&mut` of what it reads; an operation's `&mut` into its handler's state stored in an `Rc`; a stale read through a reborrow of a borrow of handler state, or through a `Buf` element reference, taken after the write (core.md §8.23 `[GAP]`; docs/roadmap.md "Known issues").

### 8.24 noalias

- **Property.** While a function runs, what its `&mut` (or `&`) parameter points to is reached by no other route that writes it, as native code's `noalias` marks assume.
- **Rules.** R-Loan (*Exclusivity*, *Handing*), R-Spawn clause 15, W-Type clause 15, R-SharedState clause 8; the lowering of core.md §1.3 (core.md §8.24).
- **proved:** the conjunct holds on every proved fragment (core.md §9 *Proofs*), whose only marked parameters are `&T` ones, so every live activation is `noalias readonly`: `theorem w4_sound` (`check₂` only) on W₄; `&mut` parameters are outside every proved fragment. The model's monitor differs from the interpreter's where core.md §8.24 states: a type parameter instantiated with a borrow is not marked, and accesses are kept per place, not per object (decision 8300).
- **model-diffed:** yes (table).
- **monitored:** yes (table).
- **rules only:** the stated differences above, on the proof's side; an `&mut` that `unsafe` code makes from a raw pointer is that code's obligation (design decision 65), and reads through such a pointer count for no route (core.md §8.24 `[GAP]`).

### 8.25 region-identity

- **Property.** A value's type names the region its storage lies in: where it is bound, returned or handed at a written type.
- **Rules.** R-Home, R-Owner, R-Canon, R-Dyn, W-Name, W-Type (core.md §8.25).
- **proved:** no; Kernel W has no such monitor and no theorem states the property.
- **model-diffed:** no (table).
- **monitored:** yes (table).
- **rules only:** a value at an expression with no written type, a `destroy` site's choice of `free` by the type there, a store into a field, what a borrow reaches, `Mem` and `Slice` regions, and a handler's owner fields, which share the instance's `_` in the checker while the monitor reads them a region each (core.md §8.25 "Not observed" and `[GAP]s`).

## What no monitor watches

| Property | Evidence |
|---|---|
| Surface elaboration (`.weir` to Core W) | none proved (model/README.md); `cargo test --test surface` holds each transcription to its Core W case's verdict and rule set (docs/architecture.md, tests/surface.rs). The checker judges only the elaborated Core W, so a wrong elaboration is a different program checked and monitored as written [INFERENCE]; a front-end bug that changed what ran with no monitor firing is in docs/roadmap.md "Known issues". |
| The native backend (`weir build`, LLVM) | differential against the interpreter only (tests/native.rs, model/README.md); no proof. Miscompiles found that way: decisions 578, 582, 3867 (a `noalias` mark on a `Ref` read), 5330, 7298, 7310; the open disagreements are docs/roadmap.md "Native code against the interpreter". The `noalias` monitor (8.24) checks in the interpreter what native code assumes. |
| `unsafe` code's obligations | the `raw` monitor and a hand review of systems.md §3.8's obligations; no Kernel W lemma covers `unsafe` internals, and an `unsafe` type's `pub` operations enter the model as trusted primitives (design decision 65, docs/design.md §13). |
| Effect limits as a theorem | the `effect-row` monitor (8.22) and its unobserved list; the extent theorem about `KW.check` is stated and open (docs/research/effect-bounds.md §4.3); rows and limits are not modelled (model/README.md). |
| `weir build --confine` | no adversarial review: defence in depth, not a reviewed security boundary (docs/commands.md `--confine`, docs/roadmap.md "Known issues"). |
| Data-race freedom under weak memory | the `data-race` monitor orders accesses by release/acquire edges and lock hand-offs, each atomic store carrying its own clock; `weir explore --weak <n>` lets atomic loads read older stores and stores go before unknown ones, `n` times a path, with no load buffering (docs/core.md §4 *Weak memory*, docs/systems.md §4.5), off by default; native `--tsan` builds (docs/commands.md); no theorem (model/README.md). |

## The trusted base

What a proved row rests on without its own proof:

- Lean's kernel, and the three axioms every theorem is pinned to (`propext`, `Classical.choice`, `Quot.sound`; model/README.md "Building and auditing").
- `weir kernel` (src/kernel/), which exports a program to the model; a program it cuts or exports wrongly is judged by the model as exported (core.md §9 *Export*).
- `KW.check`, the transcription of `weir check`, held to it by a differential (`just model-diff`, `just model-gen-diff`), not by a proof (model/README.md "What is not proved").
- The machine (model/KW/Semantics.lean), a transcription of the interpreter (src/interp.rs) restricted to the fragment, so "stuck" means "a monitor fires" only as far as the transcription is faithful (core.md §9 *Semantics*).
- LLVM and clang, which lower the native backend's output (docs/roadmap.md "What works today").
- src/native/rt.c, the native runtime.

What one native binary's safety rests on beyond the checker, its root authority and the trusted code reached from its `main` (`unsafe` blocks, linked externs, foreign effects' `link` handlers, declared extern rows) with the options it was built with, is per build: `weir build --manifest <path>` writes it (docs/commands.md `weir build`, systems.md §26.7).
