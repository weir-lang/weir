# Core W corpus — the accept/reject case catalogue

This is the case catalogue of the Core W spec, formerly §5 of core.md. The rules it exercises are in [`core.md`](core.md) §3, the monitors in §4; the decisions that changed a verdict are entries of the maintainers' decision log (CONTRIBUTING.md invariant 3). Its single source is the case files `tests/corpus/{accept,reject}/<ID>.w` (decision 158): each case line below is generated from a file's header, and `tests/spec.rs` checks that this file equals what the headers generate (`WEIR_BLESS=1 cargo test --test spec` rewrites it). Headings, intros and the §5.I future cases, which have no file, are hand-written.

Section labels keep their `§5.X` form. A bare `§N` reference below means `core.md` §N, except `§5…` (this file) and `§7` (the decision log); `decision N` is a numbered entry of the decision log.

---

## 5. Corpus

A case file holds a Core W program and, in comments:
- line 1, `// corpus.md §5.<X>[.<n>] <ID> <✅|❌> <summary>`: the subsection (and its numbered group), the ID (the file stem), the verdict (the file's directory) and the deciding rule. A ❌ summary starts with the rule set of the file's `//~ ERROR` lines, unless it says `Core W reports <rules>` (a documented divergence), which then names them; a parse rejection writes `PARSE (<W-rule>)`. The line is listed here as `**<ID>** <✅|❌> <summary>`.
- the case comment, under line 1 (under `// --- case ---` in a file with a shared setup): what the case shows and why.
- `//| ` lines after the program: the case in the provisional surface syntax, which M2's differential test elaborates. Types and handlers that aren't shown have the kinds stated.

Annotations:
- `//~ ERROR <rule> @<line>` on reject cases, one line per reported (rule, line) pair, where `<line>` is the case file's line of the diagnostic's primary span. The checker's set of (rule, line) pairs must equal the annotated set; identical reported pairs are deduplicated first. A diagnostic whose primary span is outside the case file (in the prelude) fails the case. `WEIR_BLESS=1 cargo test --test corpus` rewrites ERROR lines to the current pairs.
- `//~ UNCHECKED <violation monitor | inconclusive limit>` on reject cases that protect a dynamic property. The interpreter runs the program without the checker and must produce that result category (§7): a violation on some `coin()` path, otherwise the category of the default path (every `coin()` answers `false`).
- `//~ OUTCOME <value v | unwind "r" | halt "r">` on accept cases with a specified result, on the default path. Every `coin()` path of an accept case must end in an outcome.
- `//~ EVERY <value v | unwind "r" | halt "r">` on accept cases whose every path, scheduler choices included, must end in that outcome (the executor cases of §5.R).
- `//~ OUTCOMES <o1 | o2 …>` on accept cases whose set of distinct outcomes over every explored path must equal the listed set (scheduler choices included; the reorder-bounded completion cases).
- `//~ IO-FAULTS <n>` on accept cases that explore and run with at most `n` injected device faults per path (`Rare::IoFaults`).
- `//~ TRACE e1, e2, …` gives the exact sequence of `event("…")` observations, comma-separated; an event holding a comma is written as a quoted string (`"fatal:m: a, b"`, `\"` and `\\` escaped). `event` is a ghost operation used only by tests: it has no effect row, and the interpreter appends it to the trace. An outcome alone cannot tell "halted immediately" from "ran cleanup, then halted". The trace can, so cases about cleanup carry witnesses: a destructor and an abort consumer, each recording its own event.
- `//~ PARSE @<line>` on reject cases whose program must fail to parse with its primary span on `<line>` (grammar-level well-formedness, §7); such a case carries no other annotation.

### A. Capabilities and handlers

### B. Edges and linear values

### C. Envelopes

### D. Destruction and regions

#### D.1 Region parameters, signature origins, `heap`, and region-polymorphic callbacks (M1 WP5, core.md R-Home, R-Escape, R-Owner, R-DropRow; decisions 200-209)

Region parameters `<r: region, …>` on `fn` and `handler` items, capability region indexing `Alloc[r]`/`Free[r]`, declared result origins `-> &{v} T` and `-> &{} T` on `fn` and `op` signatures, `heap` as `main`'s `_` and a capability-served region elsewhere, region owners taking their backing `Alloc` capability (`arena[c]()`, `tracked_arena[c]()`), region-polymorphic callbacks `for<r: region> fn[a: Alloc[r]](…) -> …` and `caller` region inside bodies, and the §8 WP5 backlog.

#### D.2 `Arc`: atomically counted shared cells (core.md R-RegionRef, W-Type, R-Spawn, the migration and data-race monitors; decisions 775-777)

`Arc[r] T`, `arc[c](v)` and `arc_clone(&a)`: an `Rc` whose count is atomic, portable exactly when `T` is, with a read-only payload. Each case's `Rc` twin is named in its file.

### E. Retirement and real time

Shared setup: `let mut budget = engine.reclaimer.reserve(4)?;` runs outside the callback. The callback receives `budget: &mut RetireBudget<_>`.

### F. Migration

### G. Ambient authority

### H. Cross-rule cases (second review)

These cases sit where two properties could be mistaken for each other. Each one names the conflation it guards against.

#### H.1 Effect-free ≠ destructible

#### H.2 Hidden peer access (transitive `get⟨r⟩`)

#### H.3 Non-escaping, applied to continuations

#### H.4 Receiver protocol

#### H.5 Portable at dispatch ≠ portable at suspension

#### H.6 Declared kind ≠ actual clause behaviour

### J. Panic, termination, canonical consumers

Shared setup, unless stated otherwise:
- `#[on_abort = rollback] struct Tx: ~Destruct { … }`, with `fn rollback(self) with db` and `fn commit(self) with db`. They record the events `begin`, `commit` and `rollback`.
- `struct Guard` is `Destruct`, and its destructor records `drop:guard`.
- Root `fatal` records `fatal:<msg>` before halting.

### K. Mutation-derived cases

A `cargo mutants` run over `src/check.rs` and `src/interp.rs` against §5 A-J left 240 surviving mutants. Each case below kills at least one survivor that changes a rule or monitor decision (§7). They are part of M0's exit criterion.

#### K.1 Move and initialisation flow, places, well-formedness

#### K.2 Monitor witnesses and interpreter limits

#### K.3 Kinds, destruction, regions, retirement

#### K.4 Handlers, edges, envelopes, termination

#### K.5 Third review (decisions 22-28)

The cases below come from the third review (decisions 22-28). The monitor in parentheses is the one the case's unchecked run trips.

#### K.6 Mutation pass over the third review's code

A mutation pass over the third review's code added these cases.

#### K.7 Review after decision 35 (decisions 36–41)

The cases below come from the review after decision 35: programs the checker accepted and a monitor caught (decisions 36–41).

#### K.8 Random program generator (decision 42)

The cases below come from the random program generator (`tests/generate.rs`, decision 42). Each is a minimised accepted program that a monitor caught.

#### K.9 Mutation pass over decision 42 (decision 43)

The diff-scoped mutation pass over decision 42 added three more (decision 43).

#### K.10 Coin-path exploration (decisions 44-47)

The generator's coin-path exploration (decision 44) found continuations resumed outside their handler, a borrow stored through a `&mut` parameter, handlers installed inside `shield`, and callbacks reached through closures passed to externs. Decisions 44-47 add these.

#### K.11 Mutation pass over decisions 44-47 (decision 48)

The diff-scoped mutation pass over decisions 44-47 (decision 48) found these unpinned.

#### K.12 Concurrency and retirement areas (decisions 49-53)

The generator's concurrency and retirement areas (decisions 49-53) found these.

#### K.13 Mutation pass over decisions 49-54 (decision 55)

The diff-scoped mutation pass over decisions 49-54 (decision 55) found these.

#### K.14 Final mutation pass (decision 99)

A `cargo mutants` run over `src/check/*.rs` and `src/interp.rs` against the corpus and tests/spec.rs: 1853 mutants, 1307 caught, 340 unviable, 12 timeouts, 194 survivors. Each case below kills at least one survivor; the rest are equivalent (message or note text only, unreachable arms, perf-only cache keys) or exposed the bugs of decisions 99–102.

#### K.15 Mutation pass over decisions 108-114 (decision 116)

`cargo mutants --in-diff` over the source changes of decisions 108-114: 408 mutants, 261 caught, 88 unviable, 59 survivors. Each case below kills at least one; 15 are equivalent (message text, guards made redundant by other code; decision 116 lists them). Triaging them found two soundness holes, fixed by decision 116: the R-loan-inst-caps cases.

#### K.16 Mutation pass over decision 117

`cargo mutants --in-diff` over decision 117: 180 mutants, 45 caught, 130 unviable, 5 survivors. One is killed below; the others change message text only (`RunResult`'s `Display` of an ill-formed run with no span, and `walk`'s dereferenced-struct message, which `field_index` would report as a missing field `*`).

#### K.17 Mutation pass over decision 125

`cargo mutants --in-diff` over decision 125: 218 mutants, 52 unviable. Before the cases below, 39 survived: the `with`'s site check (decision 125's safety net) re-checks the clauses under the concrete body type, so a weakened interface check in the body instance often left the reported (rule, line) set unchanged. After them, 147 are caught and 19 survive, none decision-changing in any program found: the `Display` of `HandlerIface` and `IfaceStep`, `iface_notes` and `IfaceStep::is_resume` (notes only, now in `exclude_re`); `AnswerDestruct`'s guard → `true` (it then widens a `forget` bound back to `destruct`, and a wider bound never removes a diagnostic, so inference never keeps it); `resume_check`'s `< level` → `<=` (the body's effect it reads already excludes edges to the `with`'s own level); `glue_summary`'s `mute` test (R-bound-glue-cycle); the step rank and group mutants of `Vec<CapBound>::steps` (as in decision 120), and `infer`'s `shrinks` (`<` → `>`: a key set that is a subset cannot be larger, and no step in the corpus shrinks the key set without shrinking the message set) and `one`'s `Rule::Bound` test (no step in the corpus moves messages within one (rule, span)); and six mutants of the facts `check_handler_body` gives the instance's own capability (migration, scheduling, receiver loan, own region): only `finally[c]` names it, where an S edge to it is R-Conform, and no corpus program frees a box through the own capability of a `region`-attributed allocator. The handler `Done[f: Fatal]` and its kin below resume once, use the `with`'s value `r` in the clause, then `f.fatal("done")`, so the clause value never fixes the answer type.

#### K.18 Mutation pass over the executor (decisions 131-138): checker

#### K.19 Mutation pass over the executor (decisions 131-138): interpreter

#### K.20 Mutation pass over decisions 142-143

#### K.21 Mutation pass over decisions 238-264

`just mutants-diff` over decisions 238-264 left 12 survivors. Those that change a verdict or a (rule, line) set are pinned below; one exposed a hole in decision 259's guard stores, fixed with its cases.

#### K.22 Mutation pass over decisions 269-303

`just mutants-diff` over decisions 269-303 left 43 survivors. Those that change a verdict or a (rule, line) set are pinned below; the rest were simplified away or are excluded in `.cargo/mutants.toml` with their reason (decision 304).

#### K.23 Mutation pass over decisions 304–320

`just mutants-diff` over decisions 304–320 left 18 survivors and one timeout. Each survivor changes a verdict or a (rule, line) set and is pinned below; the timeout only loops (decision 321).

#### K.24 Mutation pass over the IDE, handler-summary, call-edge and hole rounds

`cargo mutants --in-diff` over the round (decisions 347 lists them) left survivors. Those that change a verdict or a (rule, line) set are pinned below; memo mutants are pinned by `tests/incremental.rs`, output-only ones are excluded in `.cargo/mutants.toml`.

#### K.25 Mutation pass over the showcase round

`cargo mutants --in-diff` over the `shared`-fix and resumed-body-exit changes (decision drafts of the round) left survivors. Those that change a verdict or an outcome are pinned below; output-only ones are excluded in `.cargo/mutants.toml`.

#### K.26 Mutation pass over decisions 387–394

`just mutants-diff 35b20a4` over the work package of decisions 387–394 left survivors. Those that change a verdict, a rule, a monitor or a run outcome are pinned below; output-only ones are excluded in `.cargo/mutants.toml`.

#### K.27 Fact fragment survivors (decision 411)

#### K.28 Mutation pass over decisions 412–418

#### K.29 Mutation survivors of decisions 425–428

#### K.30 Mutation survivors of decisions 429–434

#### K.31 Mutation survivors of decision 445

#### K.32 Mutation survivors of decisions 448–453

#### K.33 Mutation survivors of the refactor round after decision 475

#### K.34 Mutation survivors of comptime C2

#### K.40 Mutation survivors of decisions 551–579, checker

#### K.41 Mutation survivors of decision 565 (the fact store's split normal form and caps)

#### K.42 Mutation survivors of the review round's interpreter changes (decisions 552, 553, 560, 569)

#### K.43 Mutation survivors of decision 620 (the type-walk memo)

#### K.44 Mutation survivors of decision 618 (raw stores of undeclared type parameters)

#### K.45 Mutation survivors of decision 647 (declared op results, `keep` and `mut` fields)

#### K.46 Mutation survivors of decision 645 (first-class closures)

#### K.47 Mutation survivors of the advrev2 redesign (expr.rs, edges.rs, block.rs, eff.rs)

#### K.48 Mutation survivors of the advrev2 redesign (calls.rs, handlers.rs, dynbox.rs, diag.rs)

#### K.49 Mutation survivors of the advrev2 redesign (`declared.rs`, `iface.rs`, `driver.rs`, `mod.rs`)

Package and `.iface` survivors are pinned in `tests/cli.rs` (`package_declared_entries_are_what_callers_read`, `package_header_entry_must_read_back`, `package_fix_texts`, `check_lib_needs_no_main`).

#### K.50 Mutation survivors of the advrev2 redesign (builtins.rs, drops.rs, interp.rs, index.rs, facts.rs)

#### K.52 Mutation survivors of the advrev2 redesign (`interp/raw.rs`, `drop.rs`, `sched.rs`, `region.rs`, `bytes.rs`)

#### K.54 Mutation survivors of the advrev2 redesign (`loans.rs`, `places.rs`, `reflect.rs`, `walk.rs`, `types.rs`, `live.rs`)

#### K.55 Mutation pass over decision 685: owner brands

Survivors of `cargo mutants` over decision 685's owner brands (`bound`, `check_ty_wf_in`, the `let` annotation, result elision, brand holes, `own_self_fields`, `home_store`). Equivalent mutants are in `.cargo/mutants.toml`; `owner_brand`'s `_` mapping and two redundant arms were deleted. A-handler-generic-owner-field and A-alloc-handler-arena-field are the wrong rejection the pass found: a handler instance depended on the owner moved into its field.

#### K.56 Mutation pass over decisions 680–681: glue reach by type

Survivors of `cargo mutants` over decision 680's call graph by type (`call_graph`, `Index::glue_of`, `builtin_destroys`, `has_types`) and the type walks' `names_param` and `branching_types` (deleted by decision 7276). Each case below pins one or more; `tests/cli.rs` `header_destroys_entry_charges_callers_of_its_callers` pins the committed entry's `destroys values of` for a header `pub fn`. Equivalent mutants are in `.cargo/mutants.toml`.

#### K.57 Mutation pass over decisions 688–690: warm loop loans, facts after a test, guard facts

Survivors of `cargo mutants` over decision 688's warm-start loans (`HeadState::of`, `below`), 689's `inert` through `if` and 690's `forget_ahead`. The two warm-start cases are rejected programs whose inner loop, checked again in a closure body, must report what a cold check of the closure reports. The equivalent mutant is in `.cargo/mutants.toml`.

#### K.58 Mutation pass over decisions 702–710: owner backings and releases, guard loans

Survivors of `cargo mutants` over the checker code of decisions 702–710: owner backings in view (`backings`, `backing_uids`, `OwnerAt::in_view`), releases on the paths that may still own an owner (`Flow::maybe`, an assignment's old value), what a constructor or op argument hands its handler (`hands_instance`), the `Alloc` a `realtime` row meets through an owner whose backing is not in view, and the loans a guard, a closure or a `dyn` box ends or keeps. Each case is the program a mutant gets wrong; the equivalent mutants are in `.cargo/mutants.toml`.

#### K.59 Mutation pass over decisions 717–720: guards checked where they run, closure summaries

Survivors of `cargo mutants` and cargo-gamma over `git diff c5ab1189 -- src` (decisions 717–720): `check_on_abort`'s held diagnostics, `run_guard`'s restored lexical context, the canonical guard, `unwind`'s joined children and abort-path state, `admitted_edges`, closure summaries' ended loans and `run_ends_loans`. Each case is the program a mutant gets wrong; the equivalent mutants are in `.cargo/mutants.toml`, and code the pass showed redundant was removed (decision 720).

#### K.60 Control conformance: code runs only where the check ran it (run-order S2; decision 721)

Cases the control-conformance oracle found (`weir::conform`): every path of an accepted program must be a walk of the run-order graph its check visited, at `on_abort` guard runs and owner releases (deferred child starts went with the `Spawn` stack, decision 13500). Each case is a program whose run took an edge no check had visited, or that pins where the interpreter's walk reads the point of an activation it passed.

#### K.61 Backing entries: an owner's backing is entered where its clauses run (run-order S3; decision 722)

Cases of the backing routes: code that does not see an owner's backing (a callee, a closure or callback, a handler's clauses and `finally`, generic code destroying a type parameter's values) says so in its summary, and the code that sees the backing enters it where that code runs. The control-conformance oracle holds every accepted program to a backing entry, wherever an owner's backing runs a clause, at the point of the activation that made the owner.

#### K.62 Handler code where it runs: escapes at the perform, summaries as projections (run-order S4; decision 724)

Cases of a clause's escapes where the clause runs: a clause that runs on its perform site (`tail`, `fallible`, `terminal`) takes the aborts it escapes with through what its handler was given wherever its op runs, a perform, a callee's call or another clause run inline, and the control-conformance oracle reads those runs there. And the summaries of closures as what their exit state holds: a store a callee makes through `&mut r` of what `r` already points at is no store of the closure's.

#### K.63 The run-order graph: `with` exits where aborts cross them, closure exits each with its own stores (run-order S5; decisions 727–728)

Cases of S5's nodes. An abort crossing a `with` stops there and runs that `with`'s exit (its `finally`, the state's drop) on the state at its abort point before the guards outside it; the control-conformance oracle holds every such run to the check (`Edge::Finally`). A closure call's continuations each take the projection of the body's own exits, its return what the body's end leaves and its A edges what the body's aborts leave; a capture's value at entry is the caller's value where the closure runs, named in the summary by the capture, not by the owned captures it may be re-pointed to.

#### K.64 Loans on a closure's own capability parameters (decision 735)

Mutation survivors of decision 735: what `ClosureSig::param_loans` keeps of a closure's loans is what involves its own capability parameters; loans on the enclosing code's parameters are that code's summary's.

#### K.65 Closures checked where they are called (decisions 740–741)

A closure called by name runs its body at the call, on the state there, as the code it is written as (W-ClosureBorrow clause 4); `with_lock` runs a callback literal on the payload it lends. Cases its gate runs found: the lender's backing, a pre-existing `&out` hole, and (mutation pass) the writes a closure hands on inside another.

#### K.66 Closure bodies by block id (decision 743)

A closure literal's body is shared by every check of the literal in its unit, found by its block's id; an address found a freed guard copy's literal instead.

#### K.67 Storage that outlives a unit, judged at its exits (decision 745)

A function's and a clause's `&mut` parameters are judged at every exit by one check: what they reach borrows only the unit's outer set, holds no loan a write in the unit ended, and no loan of the referent itself.

#### K.68 The Kernel W generator's findings (decision 746)

Each case is inside the fragment and decides one place `KW.check` and weir disagreed on generated programs: path death at a `!` operand, the type of a block on a dead path, where a `with`'s exit uses its instance, published facts as sets, and the mode of a value a `shared` clause hands across its own point.

#### K.69 A closure body run through a capturing closure (decision 753)

A closure body called by name runs in its literal's context: a name whose binding a capturing closure dropped resolves to nothing there, never to the call site's binding of that name.

#### K.70 A re-pointed capture's shapes (decision 754)

A closure handed on is judged once, at its literal, and a borrowing capture that code there re-points before it runs points at each owned capture it may borrow into and at a parameter's referent (W-ClosureBorrow clause 6). A borrow taken into those depends on their shapes too: each one's variant node, and `Shared` where it is reached through a handle (R-ShapeStable clauses 1 and 3), so a write in the body that changes the shape ends what the capture reaches, and a payload is not bound through it as if it were unique.

#### K.71 A guard run inside a closure body run at its call (decision 755)

A guard around a call by name runs at the abort points inside the closure's body, which runs at the call with its literal's activations and returns to its own caller. The guard is cut back to its own site's context there: its activations, and the function its `return` would leave.

#### K.72 Mutation survivors of decisions 748–756

The decisive survivors of `just mutants-diff 4bf90fa3` over the round (decisions 748–756), one case each, its header naming the mutant it kills: `ClosureSite::remap`'s three conditions (a capability binding half mapped, the bindings kept, the names kept visible), the descent of a re-pointed capture through a box and a struct field to a place holding a shape and to a handle in front of one, the fixed `terminates` cause of a handler whose own clause loops, and the extern-row edge of the call graph that follows the body's `diverge` alone. The equivalent and output-only survivors are excluded in `.cargo/mutants.toml`, each with its reason.

#### K.74 An op's own operand at its A edge (decision 759)

An op whose A edge follows its operands owns the value they make, as a callee owns its arguments: where it aborts, it destroys that value there, checked under that edge (R-Edge clause 11). A stale `gen_set` or store through a `Gen` node destroys its value as an aborted allocation does, in the checker, the interpreter and native code alike.

#### K.76 What the reclaimer destroys with (decision 758)

The reclaimer destroys a retired value with the budget's capabilities as an argument is destroyed under a `drops` bound: one `destroyable_by` question over a pool that names effects and regions but no instance, so an abstract `T`'s `drops` capability must be the budget's own (decision 763).

#### K.77 Where a fact is forgotten (decision 761)

One routine per way the storage a fact names may change: a closure called by name forgets only as its body runs, a `for` bound is bound where it is read, and an `&mut` argument lending a place behind a handle writes region storage (decision 764).

#### K.78 Code beside a `par` branch's children (decisions 762, 765, 766)

A child spawned or started inside a `par` branch runs beside the sibling branches: a cross-thread child's `&mut` capture of storage declared before the `par` is shared (R-Spawn clause 19), and a same-thread child's writes to it are the branch's (R-Par).

#### K.79 A `cancel` whose cleanup may suspend (decision 767)

`cancel k` drives the cancelled body's cleanup on this frame, as a non-tail `resume` drives the body: where that cleanup may suspend, the `cancel` is a scheduling point of the code running it, where the executor may run another task (pending children went with the `Spawn` stack, decision 13500).

#### K.80 Mutation survivors of decisions 757–767, and a `shared` handler's `finally` re-entering its own clauses (decision 768)

The decisive survivors of `just mutants-diff e5cdf577` over decisions 757–767, one case each, its header naming the mutant it kills: `variant_storage`'s handler-state arm (a capability's state reached outside a clause), the `par` mark's boundary (the branch index is the mark's slot, borrowable inside the branch), and `own_operand`'s pending mark at an allocation and a `gen_set` panic site. The mutation triage found decision 768: in a `shared` handler's `finally`, a perform on the own capability enters clauses that write its `mut` fields, which no loan conflict reports, so it retires `self`'s variant nodes.

#### K.81 A `par` branch's writes by the storage they reach (decision 769)

A write in a `par` branch races its siblings when it reaches storage declared before the `par`, whatever local it goes through: a borrow the branch declares and moves the shared `&mut` into, as decision 765 found for a child's captures.

#### K.82 A `held` task's suspension under a `finally`, for the installer's children (decision 771)

A `finally` that resumes a `held` task suspending past its `with` is a scheduling point of the code installing it, at the `with`'s exit (the installer's pending children it once started there went with the `Spawn` stack, decision 13500).

#### K.90 Mutation survivors of decisions 775–777 (`Arc`)

`just deep 4117565b`'s mutants over the `Arc` change: the count mode where types meet (`may_same`, `arc_clone`), the `Rc` arms the pattern change touched in glue lookup, interior mutability, shape writes and glue homes, and the freeze on a computed type.

#### K.100 Allocation through an owner writes its allocator state (decision 774)

Every allocation through a region owner writes its allocator state (an arena's bump pointer, a pool's free list) and what its backings' clauses write: through the owner itself (`alloc_ref`, `gen_new`) or through its `alloc` capability, whichever built-in or call uses it, and an allocation built-in charges a bound instance's writes as a perform does. The data-race monitor records the allocator state at every allocation through an owner. Code that allocates through the owner without seeing it, through a capability parameter or a forwarding instance's Δ_inst, is kept to one thread by the token: an owner's `alloc` token is not portable, nor is an instance over it (decision 831).

#### K.103 What `par` branches share, by the storage a write lands on (decision 779)

A write in a `par` branch is compared with what the branches share by the storage it reaches, not by the local it goes through: a branch's own alias of a shared `&mut`, in its code, in a closure it calls or hands on, in a callback or a handler instance, writes the shared storage. A closure literal written in a branch is judged where it is written as if it ran there, wherever it goes.

#### K.104 A closure literal in a `with` body, beside its instance's readers (decision 780)

A closure literal handed on is judged where it is written; the enclosing `with`s whose instances read what their fields borrow on another strand while the body runs are part of that check, so its writes meet those readers wherever it runs.

#### K.110 What runs beside a write, asked once (decision 783)

R-Spawn × R-Par simplification attempt: every write is compared with what runs beside its code where it runs, by one routine over one context value (`write_beside`, `Ctx::beside`), so a check that answered it again for one route is gone, with a case pinning the route the remaining comparison covers.

#### K.111 A child of a `par` branch is the branch's code (decision 784)

A cross-thread child spawned in a branch is judged as the branch, wherever it runs: what it writes of the storage the branches share is R-Par at the write, and its capture of a shared `&mut` it only reads through is no longer an R-Spawn on its own.

#### K.112 Closure values reach indirect calls only from bindings without their literal, natively (decision 880)

A `fn` value flows only from a literal through `let`s and arguments (W-FnValue), and native lowering calls a parameter directly in an instance specialised to the literal it was given. These pin that a literal that suspends, or whose function exists only per direct call, builds beside an indirect call of its signature that only other literals reach.

#### K.113 A `with` body's frame on a suspending recursion, natively (decision 881)

A `with` body is the code of the unit it is written in, so on a recursion through suspension its frame comes from the capability the unit's frames come from (R-FrameAlloc clauses 5, 6, 8). This pins the native lowering taking it from an arena.

#### K.114 A glue's `Free` served by an `Alloc`, natively (decision 882)

A glue capability parameter that names no region takes the innermost capability that is or includes its effect (`Alloc : Free`), in the native lowering as in the checker and the interpreter, for the struct's glue and its fields'.

#### K.115 Allocation through a pool's `alloc`, natively (decision 884)

A block through an activated pool's `alloc` is a node of the pool that no handle names, given back at the pool's release; its `free` is the owner's and gives nothing back before.

#### K.116 A closure literal handed to the function that supplies its capabilities, natively (decision 1000)

A literal with a capability parameter of an effect no root handler serves has a function only per direct call (decision 410); handed to a function, it is called there directly, in an instance of that function specialised to it, as a literal that suspends is.

#### K.53 Mutation survivors of the advrev2 redesign (`check/index.rs`, `check/layout.rs`, `check/raw.rs`)

#### K.51 Mutation survivors of the advrev2 redesign (storage.rs)

#### K.144 A `comptime match` view of handler state is this entry's borrow (decision 992)

#### K.145 `slot_done` reads every thread's running count (decision 992)

#### K.146 Only a `cross` handler's `held` parameter takes a `move(…)` list (decision 1130)

#### K.147 `move(…)` lists' guards, captures and call-graph edges (decision 1131)

#### K.148 `bytes_storage` makes storage only of bytes that live as long as the instance, and lends their field (decision 1280)

#### K.149 A bounded loop ends on its entry joined with its back edge (decisions 1480, 8720)

A counted `for`, a field loop and a reflected literal may run no iteration, so what follows them holds on the path that runs none: the entry's facts, origins, initialisation and ownership (a counted loop's facts with its range empty) joined with the back edge's.

#### K.150 What a generic body destroys a `T` with is its `drops` bound's capabilities (decision 1490)

The call checks destroying `T`'s argument against the capabilities it supplies for `T`'s `drops` bound, so where the body destroys a `T`, the capability each glue parameter and box reclaim resolves to must be the bound's: none outside it inner in scope, or earlier in `destroy[…]`.

#### K.151 Mutation pass: token holds, held arguments, handing, write-back and supply blame (decisions 1540–1541)

The survivors of `cargo mutants` over the checker's token-hold deferral (decision 1500), held-argument blame (decision 1401), `drops` resolution (decision 1490), pending-child loans (decision 1461), `bytes_storage` operands (decision 1280) and place handing (decision 1310), each killed by the case that tells its verdict apart; the write-back's survivor was a wrong rejection, fixed by decision 1541.

#### K.152 Mutation pass over 228c9201: loop exits, binder loans, frontier, handing (decision 1550)

Each case kills survivors of the work-package gate's `cargo mutants` run over decisions 1141, 1310–1311, 1460–1461 and 1480.

#### K.153 `realloc_raw`'s checks, limits, placement and memory, and `free_raw`'s op (decision 1560)

The mutation pass over `realloc_raw` (decision 1420): its type without a pointer, R-UnsafeOpaque on what it moves, the slot-0 and length test, the slot limit, an arena's in-place growth of its newest block, and the memory the moved-from allocation returns; and the op `free_raw` enters.

#### K.154 A destruction checks each glue instance's destroyed arguments once (decision 1570)

A glue instance checks the arguments its glue destroys against the capabilities supplied to it (R-DropRow clause 16). Where destroying one reaches the same instance with the same capabilities again, that check is the one in progress; the checker overflowed its stack on the cycle, and took 2^depth checks on a nest.

#### K.155 A `with_lock` callback sees the backings its payload brought (decision 1580)

The callback's body runs on the payload, and a borrow of it depends on the backings the lent storage brought, as a borrow of that storage does: an allocation through the payload's owner enters them where it runs, in the body or in a child the body spawns; one whose backing is out of view at the lock is its caller's.

#### K.156 A borrow of an owned `self` field points to the field's own node (decision 1590)

In drop glue and `finally` a non-copy field of `self` is a node of its own, which a borrow of a path into it points to: a call's write-back stores no borrow of it into `self`.

#### K.157 A pending cross-thread child moves the frames below where it starts (decision 1600)

A cross-thread child whose `S` edge on an instance bound outside it suspends the spawning task's frames was a migration point at its spawn alone. It may start at any later scheduling point before its block ends, and then the frames below that point move with it, those of the clauses the point runs included (R-Spawn clause 11). A local child runs on the task, so one whose body moves the task does the same from wherever it starts (decision 3200); and a child may start at its block's end, with the value held, or at a scheduling point inside another pending child's body, whose frames then move (decision 3201). Deferral went with the `Spawn` stack (decision 13500): a task starts at its hand-over, and the cases kept here pin migration at that point.

#### K.158 A structured exit's `finally` aborts to the `with`s it crosses (decision 1610)

A `return`, `break` or `continue` runs the `finally` of each `with` it crosses on its own path. An abort that `finally` takes, to an outer `with` or across one, is a path of that `with` like the body's: it ends the `with` there, or runs its exit and goes on (R-OnAbort). The check kept such a path with the exit's and dropped it.

#### K.159 Mutation pass over the post-gate fixes: a token the start point runs, a pool's instances up to regions (decisions 1620–1621)

The survivors of `just mutants-diff 2c86c39b` over decisions 1541–1600. Where a pending cross-thread child may start, the moving task holds the tokens of the clauses the point runs only if it may suspend in them or reach a scheduling point there. A destruction whose destroyer looks its glue's capabilities up in a pool itself (a callee's `drops` bound) may take any that is the glue's instance up to regions, so each must be it exactly.

#### K.160 A structured exit ends each scope as it crosses it, after the `with`s inside it (decision 1630)

A `return`, `break` or `continue` leaves the scopes between it and its target in run order: those inside the innermost `with` it crosses, then that `with`'s exit, then the scopes out to the next. A child pending in an outer scope may start at a scheduling point of a `finally` the exit runs, or of a clause such a `finally` performs on (R-Spawn clause 10). The check ended every scope at the exit, before those `finally`s.

#### K.161 A closure's captures are the bindings its names denote, not every binding they spell (decision 1640)

A closure captures what its body names (W-ClosureBorrow clause 5). A local a later binding of its name shadows is named by none: the body's `q` is the innermost `q`. The check matched names by spelling, so a shadowed local holding a dead shared loan was a capture, and what it borrowed counted as behind it where the body runs, though nothing held it while the child was pending.

#### K.162 A retired owner releases through its backing where the reclaimer may destroy it (decisions 1650–1651)

Under `destroy_inline` a `retire` into a full budget destroys the value there, so an owner it is, holds or borrows gives its storage back through its backing at the `retire`, which enters the backing there as a `destroy` does. Otherwise the reclaimer releases it at `destroy b`, on its own thread, so the backing's token goes there with it and must be portable.

#### K.163 Mutation pass over the structured-exit and inline-retire fixes: per-point releases, crossing exits, what a retired non-owner enters (decision 1660)

The survivors of `just mutants-diff ab5c5387` over decisions 1630 and 1650. Exits joined to one target each release the owners of the scopes they end at their own point. Only an exit that crossed a `with` takes its clause point; one recorded before the `with` is in the same flow, joined by target, but never ran there. A `retire` that destroys a value inline enters backings only for an owner it is, holds or borrows by its type.

#### K.168 A pending child's start is one effect, done at every point where it may start (decisions 1680, 1845, 2200–2202, 2340, 2341)

R-Spawn's simplification attempt after decisions 1390, 1600 and 1640. A child's start is recorded once at its spawn, whichever form the argument takes, and the spawn does its migration; each later scheduling point and the block's end do what the pending starts do, through `Checker::starts`. A `resume` whose body may suspend started its pending children by a route of its own, never judged on what they enter (decision 1845); it is now such a scheduling point. (Pending children and their starts went with the `Spawn` stack, decision 13500; the scheduling points stay, as points where the executor may run another task.) The R-Loan and R-Spawn attempt of decision 2200 made a scheduling point one fact of what code does, which the code running it inherits: every `resume` and `cancel` is one, since the body it runs (a parked body, a `held` task) may suspend under a handler it installs itself (decision 2201), and so is a callback a clause calls, for the clause's own instance (decision 2202). Drop glue a destroyer sees only at a type parameter is code it cannot see: an instantiation whose glue may reach a scheduling point or move the task by itself, where the destroyer's `drops` capabilities could not, is R-TypeBound (decision 2340); a `destroy_inline` `retire`'s glue is a scheduling point there (decision 2341).

#### K.178 A pool's `alloc` inside a closure, natively (decision 1781)

A closure literal with an `Alloc[r]` parameter is one function per allocator kind its calls supply; a pool's `alloc` binds the function's allocations to the pool passed, each block a node of the pool no handle names, given back at the pool's release. Frames through a pool's `alloc` are §5.X.2 and §5.X.5.

#### K.170 R-Owner simplification attempt: an owner's allocator state is one storage node (decision 1700)

An allocation through an owner writes the owner's allocator state, `Storage::Allocator`, storage of its own that no handle into the region reaches (R-Owner clause 13), as the data-race monitor's `Loc::Allocator` is a location of its own beside the region's values and pool slots. A cross-thread child reading a box in an arena while its parent allocates is accepted; a pool's node allocation also writes the slot the node takes, so a child indexing the table is not.

#### K.182 A capability-outlives bound: `inside(x, …)` (decision 1820)

A capability parameter's bound may say that the supplied capability's `with` is installed inside the lifetime of another capability parameter, a borrow parameter's referent or, in a callback type, the literal's captures. A `held` task through that capability may depend on what the bound names (R-Held clause 5); each call checks the nesting where it is, or the caller's own bound, blamed on that bound where the caller's is a parameter (R-Bound clause 14). Without the bound, R-Held clause 5 is unchanged. Decisions 1822–1824 hold the task where it runs: under a `cross` handler it runs beside the code that spawned it until its `with` ends (R-Spawn clauses 14 and 19), a call holds what it lends through `inside(l)` as such a task, and `inside(captures)` compares what the called literal captures.

#### K.184 Precision: what a callee can store into, a `bytes_storage` operand bound to a local, a frozen field's referent, an allocator hand-off, a task-from-task capture (decisions 1840–1844, 1847–1848)

Recorded precision gaps closed without a clause: a call's write-back stores nothing into an argument the callee sees only at type parameters no capability it takes names (R-Store clause 5); `bytes_storage`'s operand may be a local the body binds only to a borrow of a place under a field of `self` and names only as such operands (R-UnsafeScope clause 10; A-bytes-storage-named-borrow, §5.K.148); and a shared borrow in a field not declared `mut` lends no place a write meets (R-Loan clause 14; A-loan-excl-self-referent-other-field, §5.S.2). Each relaxation has a reject neighbour here pinning its boundary; a type parameter under a `canon`/`reflect` bound stays a holder (decision 1843), and so does an argument reaching storage of any type parameter through a `Mutex` payload, where the callee may store a value of it whole (decision 1844).

#### K.192 Mutation pass over decisions 1680–1880 (decision 1920)

The survivors of `just mutants-diff c22309cb` that change a verdict or outcome: which locals start at a block's end, the device built-ins' root capability, a closure's copy of a captured capability's `inside` nodes, which storage `beyond` counts, `inside` naming itself, `bytes_storage` operands bound to locals, a frozen field's lookup, the fault errno and the reactor's short counts. Two other kills are `tests/cli.rs` tests: the header `writes regions` reader and the cancel path's fault choice.

#### K.193 Mutation pass over decisions 1900 and 1844–1848 (decision 1921)

The survivors of `just mutants-diff c22309cb` after round 1680–1920 that change a verdict or outcome: the task a literal's body hands the enclosing code through a captured capability (its record, its renamed dependencies and copies), `inside(captures)` outside the unit, which children are portable at a suspension, an inner literal's writes of the enclosing literal's captures, and a closure-less fn value's writes as a child.

#### K.194 Mutation pass over decisions 3856–3880 (decision 3886)

The survivors of `just mutants-diff f768cb20` that change a verdict or outcome: SIMD and float built-ins in the checker and the interpreter, conversions, aligned storage in the interpreter's allocators, alignment layouts

#### K.195 Mutation pass over decisions 3881–3893 (decision 3894)

The survivors of `just mutants-diff 5b904ecd` that change a verdict or outcome: the interpreter's bitwise atomics on `Int`, fixed-width and `Bool` cells, the type hints built-ins hand their later operands, the new value of `compare_exchange[_weak]`, and `slot_reap_at`'s index.


Placed before `### L. Fourth-review hardening cases`, then `WEIR_BLESS=1 cargo test --test spec`.

#### K.196 The round gate's mutants-diff over c44e5395

The survivors of `just deep c44e5395`'s mutants-diff that change a verdict: array built-ins whose operand or array type is in error or borrowed shared, the hint an array repeat hands its element, a `canon` bound naming another type parameter, a `canon` installation's later arguments, the region a capability supplied by name serves, which traits admit a region-bound handler and which regions a handler's region parameters cover, a canonical handler's nested trait capabilities when it is the only one, and what a stateful trait's nested results may borrow, resolution's depth bound, `disk_lose`'s descriptor operand, the region a callee's `_` is at an instantiation, the region owners an `&mut` argument's storage gains, the place a value in a generic handler's clause lends and the regions it reaches (decision 4062, and outside clauses the precision it does not get), what `discard` of an array or mutex reads of its element, and the stored callback's `get⟨t⟩` an array or outer literal keeps (hole 4570).

The fact fragment's (R-OverflowFact, R-EntryFact; decisions 4431, 4432, 4550): which side of a sum or difference each operand bound gives, the type's range an operation operand lies within and a call's result does not, a bound naming the local an assignment replaces, and the forms that keep a value or a length of the fragment (a block's tail, a `Str` `const`, an array literal argument, a view in a block).

#### K.197 The Lean model's monitors no fragment case reached (decision 4904)

`just model-mutants` (`model/mutants.py`) made each `viol` of `model/KW/Semantics.lean` a no-op and reran `kw` over the pinned fragment. A survivor is a stuck state no case inside Kernel W reaches, so the soundness theorems' meaning there rested on nothing `model-diff` compares. Each case below is inside the fragment and reaches one such state, unchecked, in the model and in the interpreter alike. The two `R-model-frozen-*` cases (decision 6812) pin a stuck state that is no `viol`, so the mutation pass cannot see it: frozen-referent through the stamp a handle zone carries (decision 6701), which `model-diff`'s unchecked comparison alone ties to the interpreter.

#### K.198 R-Store simplification attempt: a holder keeps what a value of its type keeps (decision 5080)

The attempt restated R-Store's two clauses grown since decision 3892 as one kernel: storage gains of what it is handed what a value of its type keeps (R-Escape clause 1), and storage behind a parameter is typed by the borrow pointing at it. Its prototype P2 typed the storage behind a parameter by the borrow-typed fields alone; the cases below pin the type-argument route that prototype dropped.

#### K.199 The round gate's mutation pass over 27b1686c..7ff68178 (decision 5105)

`just deep f58bc8db` mutated what decisions 5021 and 5041 changed. The raw built-ins of a pointer the interpreter holds no allocation for: a foreign pointer's mark bits and a null pointer's address.

#### K.200 The round gate's mutation pass over 27b1686c..7ff68178 (decision 5095)

The survivors of `just deep f58bc8db`'s mutation pass that change a verdict and no extended case pinned: the one-unit destroy loop over a `Ptr[foreign]`, and the facts an abort to a `with` forgets about the locals it ends, which show only through the relation cap.

#### K.201 The round gate's mutation pass at d3684746 (decision 6050)

The survivors of `just deep d3684746`'s mutation pass in the checker's scope bookkeeping that change a verdict: the well-formedness memo of decision 6042 (`WfMemo`, `wf_plain`, its reset, `wf_marks`), which keeps a type only where no report was made, per unit and type-parameter stamp, and never one naming a region; and the field binder's type parameter, which ends with its loop (`ScopeTParams::pop`).

#### K.202 Round r6110's landing mutation pass over StatelessShared (decision 6192)

The survivors of the mutation pass over StatelessShared's lines (a stateless handler's token is portable) that change a verdict: what a `shared` bound admits of a handler given a stateless exclusive token (`CapSig::shared_portable`), and the fixed cause an exclusive handler with fields keeps whatever it is given (`sig_why`).

#### K.203 The round gate's owed mutation pass over c111f70d..bb11736d (decisions 6211–6299)

The survivors of the mutation pass every `src/` line since `refs/weir/mutated` still owed (round r5160's, effect bounds', rounds r5700 and r6110 and the idiom sweep: 2,771 mutants) that change a verdict, a (rule, line) set or a run outcome.

#### K.204 Round r7100's landing mutation pass over MonitorViews (decision 7104)

The survivors of the landing pass over frozen-referent's views, moved homes and `dyn` calls (decisions 7100–7102; mutants.land/5fbef268-6c20c780.txt) that change a run outcome: what a use of a raw view whole checks (`view_stamp`), what a pointer read past a handle freezes (`ptr_past`), and which objects a store through a span whose home was taken apart stamps (`M::set_home`, `M::home`).

#### K.205 Round r7400's landing mutation pass over SimdCodec (decision 7528)

The survivors of the landing pass over the vector forms of round r7400 (mutants.land/029b1487-8eeecf5d.txt) that change a verdict or a run outcome in Core W: the hint an operand beside a vector `T` takes from it (`check_by_sig`), and a lane-wise built-in's scalar operand where only a shift amount may be one (`simd_lanewise`). The surface ones are tests/surface cases (A-surface-simd-operand-hints, A-surface-simd-shift-amount-typed, A-surface-simd-madd-result-type, R-surface-simd-load-array-view).

#### K.206 Round r10817's triage of old mutation survivors (decisions 10860–10869)

The decision-changing ones of the survivors earlier rounds left untriaged (the checker's 22 old gaps of round r10335, the carrier scope's seven of round r10144, the surface elaborator's of round r10335), each a case its mutant fails, probed on the pass's own build.

#### K.207 Programs the self-hosted toolchain judged or ran wrong (round r15753)

Found by running generated, mutated and crossed programs through the toolchain in `selfhost/` and `weir` side by side, each shrunk to one cause. The `A-` cases were refused or run wrong there, or are a refused program's neighbour; the `R-` cases were taken.

<<<<<<< HEAD
||||||| c76c1b424e




















































































































































=======




















































































































































>>>>>>> r16610-rulings

#### K.208 Programs that tell a broken check from the whole one, found by its mutants (round r15753)

<<<<<<< HEAD
||||||| c76c1b424e














































































































































=======






































































































































































>>>>>>> r16610-rulings

### L. Fourth-review hardening cases

A fourth review (two code reviews, an interpreter review and an adversarial pass) found checker-accepted programs that trip a monitor, plus gaps in the monitors themselves. Each case below pins one fix (§7 decisions 56 onward).

#### L.1 Expression facts and error recovery (decision 57)

#### L.2 Interpreter oracle (decision 56)

#### L.3 Flow analysis (decisions 59–65)

#### L.4 Dependency nodes (decisions 66–78)

#### L.5 Typed continuations, clause edges and `finally`'s own capability (decisions 79–87)

#### L.6 Thread-affine tokens (C4b, decision 88)

#### L.7 Spawned children: deferral and contention (C4b, decision 89)

#### L.8 Handler state that needs destruction (C4b, decision 90)

#### L.9 Tracked release lists in types (C4b, decision 91)

#### L.10 What the reclaimer runs (C4b, decision 92)

#### L.11 `discard` and `elsewhere` (C4b, decisions 93-94)

#### L.12 Declaration well-formedness (C4b, decision 95)

#### L.13 Diagnostic locations (Final)

Each case puts the offending construct on a different line from the item or block that encloses it, so the annotated line pins the primary span (decision 98).

#### L.14 Loops over `retire` and diverging `with` bodies (decisions 96–97)

#### L.15 Shadowed callbacks and written regions (decision 99)

#### L.16 Temporaries, boxed copies and deferred clauses (decisions 100-102)

#### L.17 Release lists across branch joins and consuming positions (decision 103)

#### L.18 Rule coverage: every diagnostic rule has a case (Final)

### M. Coverage-derived cases

A line-coverage run (cargo-tarpaulin, llvm engine) of §5 A-L, the spec check, the examples and 1500 generated programs left checker and interpreter branches that nothing executed: diagnostics no case triggered, monitor arms no unchecked run reached, acceptance paths no case exercised. Each case below executes at least one of them. Several pin only that an already-reported error is not reported again. They are part of M0's exit criterion.

#### M.1 Names, arity and types

#### M.2 Ownership, destruction and cleanup

#### M.3 Edges, handlers and regions

#### M.4 Parse-level well-formedness (`//~ PARSE @<line>`)

A parse rejection is written `❌ PARSE (<rule>)`, naming the W- rule (or the grammar or a parser limit) the parser enforces; its file carries `//~ PARSE @<line>` and passes when the parse (`weir::Analysis::new`) fails with its primary span on that line.

#### M.5 Acceptance paths no case exercised

### O. Soundness holes found by the §8 audit

Writing §8 found programs that `weir check` accepted and `weir explore` ran into a monitor (decision 107). Each entry below the subsection headings was first one root cause with its smallest witness, the §8 entry it broke named in brackets; decisions 108-114 fixed them in M1 WP0, transcribed each program with its `//~ UNCHECKED violation <monitor>` line, and added the variants and the accepted neighbours each fix must not reject. An entry marked *decision needed* names the alternative the fix chose against.

#### O.1 Edges at loops and `resume`

#### O.2 Origins of `resume` and `abort` values

#### O.3 Boxes, owners and region identities

#### O.4 Receiver loans

#### O.5 Migration

#### O.6 Drop glue capabilities

#### O.7 Found while writing the §8 WP1 backlog (decisions 121-123)

#### O.8 Tokens resolved lexically (decision 127)

### P. Modular checking (M1 WP1, decision 120)

Every function is checked once, reachable or not, under bounds on its capability parameters (R-Bound, §3.7): `main` under the root's capabilities, a `pub` function under the bounds it declares, any other under the bounds inference gives its body. A capability supplied for a parameter must satisfy its bound. Every handler's clauses and `finally`, and every struct's drop glue, are checked once the same way (decision 125): a handler under bounds on Δ_inst, its answer type or answer bound and its resume envelope, which each `with` must satisfy; glue under bounds on its capabilities, which each `destroy` must satisfy. Since decision 126 inference is constraint generation: each failure blames the first fact of its blame-table row whose causes are all the unit's components, and the bounds are met with those constraints until the check emits none that narrows them.

#### P.1 Backlog of §8 (WP1 bullets)

#### P.2 Handlers and drop glue checked once (decision 125, §8 WP1 bullets)

#### P.3 Defaults by rule and for `pub` bounds (decisions 139–141)

### Q. Kernel model proofs (§9)

Cases the proofs force. The proved checker `check₂` (before it `check₁`) is simpler than weir's (§9 "Proofs"); each class of program it rejected and weir accepts has a case here, which `just model-diff` lists under "W₂ stricter than weir". Decision 130 left one class (A-guard-in-with-outer-local), and decision 799 removed it (a crossed guard runs on each abort's own context); decision 800 removed one that 799 left (A-guard-never-in-with: a `!` guard ends the abort it crosses); the cases of the removed classes stay as accept cases. The soundness holes the proofs found (decision 124; a call's result read through its arguments, decision 597) have their cases here too.

### R. Executor subset (core.md R-Par, R-Held, R-SharedState; decisions 131-135)

The cases of systems.md §8.7 and §5.7, the verdict changes R-SharedState forced (decision 133), and the boundaries of each new rule. They are Core W, not surface syntax. The `Pool` executor of the `A-exec-*`, `R-exec-*` and `R-par-not-strict` cases is the shared setup of their files: an `Exec` effect (`waker`, `park`, `wake`, `readable`, and `spawn(f: held fn() -> Unit)`), a fallible `Stop` handler that exits the scheduler loops, and a `Pool` handler, the same in each file.

#### R.1 The executor

#### R.2 R-Par

#### R.3 R-Held, R-Par and R-Escape

#### R.4 R-SharedState (systems.md §5.7)

#### R.5 Long-lived services (core-examples.md §14)

#### R.6 Completion I/O (core.md R-Device, R-Sys; systems.md §11; decisions 385, 387)

#### R.7 `par` widths (core.md R-Par clause 3; decision 1370)

#### R.8 Choices (core.md §4 `choice`; decision 4000)

#### R.9 Task groups (core.md R-Held clauses 1 and 11, R-Device clause 15; decisions 12840–12869)

Each case installs a corpus-local executor (`Exec`, a `Slots` table, `par` workers and the joined-parked sweep) and a forwarding handler (`Scope`), the shape std's `Pool` and `Scope` take.

### S. Loan kernel (WP1c, decisions 144-150)

#### S.1 Mutation pass over decisions 144-146

#### S.2 Exclusivity (`&mut` exclusive, `&` freezing; decision 644)

#### S.3 Handing by place path (R-Loan clause 17; decisions 1310–1311)

Borrows handed together whose place paths are apart meet only through what they reach beyond those places; the neighbours whose paths meet keep their R-Loan, each witnessed by the `shape` monitor.

#### S.4 Two-way exclusivity (R-Loan clause 14; decisions 7180-7196, 7200)

Each `R-loan-shared-ends-mut-*` case is one route of the round's LoanAudit holes (classes H1-H6), accepted at `bd8dc47bf` with frozen-referent firing and now R-Loan: a shared borrow of a place ends a live `&mut` of an overlapping place (T1), or, for H4, the write past two handles ends the shared loan it goes through. Each `R-loan-use-ends-reborrow-*` is its reborrow form, `w = &*m` held across a use of `m` (T3). Each has an accepted neighbour differing in one thing: the shared borrow taken after the `&mut`'s last use, a reborrow read before the write, the place read directly, a distinct field or local, a two-phase operand, storage past a handle.

#### S.5 Owned cells (W-Type clause 21; decisions 7750-7752)

What shared-reached storage owns is immutable through it: each `R-owned-cell-*` case writes an owner (a `Box`, an inner `Rc`, a `dyn` box, an array of boxes) in place in an `Rc` payload, a `Ref` target or a `shared` receiver's state, by a built-in or a callee given `&mut`, while a borrow through another copy or clause points into it; each `A-owned-cell-*` case is a neighbour the rule keeps (an owning-nothing place written, a borrow read with no write, a `Mutex` changed in `with_lock`, an exclusive receiver, `gen_set`).

#### S.6 Handle holders (R-Loan clause 24; decisions 7820-7821)

A shared borrow into an `Rc` or `Arc` payload lends, shared, the place holding the handle: each `R-rc-holder-*` case replaces that place (a local, an `Arc`, a struct field, an `&mut`'s target, a `Box` payload, an exclusive receiver's state field) directly, in a closure, in a callee handed `&mut` or in a loop while the borrow lives, then destroys the old handle's last copy, so the borrow's read is object-liveness unchecked. The `A-rc-holder-*` neighbours keep what the loan does not cover: a clone kept, a `Ref` copy, a holder behind a shared borrow, the payload written in place, another field, code writing through an `&mut` in the payload.

#### S.7 Copies of an `&mut` (R-Loan clause 14, design decision 86; decisions 7940-7943)

A copy of an `&mut` read out of a place `p`, or of a `copy` value holding one, is the reborrow `&mut *p` (`&*p` where an `&T` is expected). Each `R-mut-copy-*` case copies an `&mut` (a function's or clause's parameter, a local, a state field, a struct field, a payload) into an instance, a callee, a struct literal, a block, a closure or a second instance, by a `let`, a call argument, a constructor argument, a field, a store, a return through `id`, or a `copy` holder, and writes through the other copy while a borrow taken through the first lives: the witnesses of decision 7810 and the routes of the hunt in spikes/r7820-mut-copy/. The `A-mut-copy-*` neighbours use the copy before the source is written, after the source's last use, or as a two-phase operand; `A-mut-read-under-live-mut` and `A-mut-two-phase-every-operand` are the two permissions Weir keeps where Rust refuses (decision 7941).

### T. Sum types, `match` and R-ShapeStable (M1 WP2, decision 160)

Enums, variant construction, by-value and by-borrow `match` (W-Match), R-ShapeStable (`shape` monitor), and the §8 WP2 backlog.

<<<<<<< HEAD
||||||| c76c1b424e





























































































































































































=======





























































































































































































>>>>>>> r16610-rulings

### U. Structured exits (M1 WP3, core.md W-Exit; decisions 165-169)

`return`, `break`, `continue` and labelled loops `loop 'l { … }`: not A edges (no `on_abort` guards run; W-ExplicitDrop and R-Linear scan live locals, pending operands and `finally`'s `self` fields at the exit); crossing `with` runs `finally` and `with_exit`, crossing `retire_from` runs `end_retire`, leaving a block runs its tail and held-origin checks and `end_scope`'s `Child` checks, and `return` runs `check_fn_body`'s exit checks.

### V. Parametric polymorphism, atomics, locks and portable callbacks (M1 WP4, core.md R-TypeBound, W-TypeArity, R-AtomicOrd, R-Envelope, R-SharedState, R-Spawn; decisions 175-184, 210-214)

Type parameters `<T: bounds, …>` on `fn`, `struct`, `enum`, `effect` and `handler` items, explicit type arguments `<τ, …>`, structural kinds of generic types, `drops {c, …}` bounds on `fn` and `handler` type parameters (a struct's or enum's instance takes its drop row from its arguments, decision 642, which deleted design decision 53's homed default), generic `Option<T>`, `Result<T, E>` and `Throw<E = Str>` in the prelude, `Atomic[T]` with `Ordering` (R-AtomicOrd), `Mutex[T]` with `Lock.with_lock` (R-LockEnvelope), `portable` callbacks (`f: fn(…) -> τ portable`), and the §8 WP4 backlog.

### W. Fixed-width integers and panic sites (M1 WP2b, core.md R-IntLit, R-Convert, R-PanicSite; decisions 190-192)

Fixed-width integer types (`i8`…`usize`), literal range and context typing (R-IntLit), explicit conversions (`from`, `try_from`, `wrap`, `sat`; R-Convert), trapping arithmetic and `Option` unwrap built-ins naming a `Panic` capability (`add[p]`…`rem[p]`, `unwrap[p]`, `expect[p]`; R-PanicSite), and panic-free wrapping (`+%`, `-%`, `*%`), saturating and checked operations.

#### W.1 Fact fragment and proved arithmetic (M3; core.md R-OverflowFact; decision 411)

Each fact form of the M3 fragment (R-OverflowFact clauses 2–16, R-EntryFact, R-Invariant, R-Disjoint, slice `s.len`, and `for x in &v` index loops) has one accept case and one reject case below; a reject that protects a runtime property carries `UNCHECKED violation fact`.

| fact form | accept | reject |
|---|---|---|
| comparison condition in `if` (`<`, `<=`, `>`, `>=`) | `A-overflow-counter` | `R-sub-proved-unordered-add` |
| `==` in `if`, `!=` in `else` (divisor) | `A-div-nonzero-else` | `R-div-eq-then-zero` |
| assignment of a fragment value | `A-overflow-fact-copy` | `R-overflow-fact-killed` |
| `x = x + c` shift | `A-overflow-shift-let-copy` | `R-overflow-shift-then-add` |
| type range of an integer local | `A-type-range-sub-zero` | `R-type-range-sub-one` |
| field terms through borrows | `A-fact-field-terms` | `R-fact-field-alias-write` |
| declared entry fact (`requires`) | `A-entry-fact-call` | `R-entry-fact-unestablished` |
| inferred entry fact | `A-entry-fact-inferred` | `R-entry-fact-inferred-unestablished` |
| struct invariant (R-Invariant) | `A-invariant-span` | `R-invariant-break-then-read` |
| slice length `s.len` | `A-slice-sum` | `R-slice-index-unproved` |
| index loop over `Buf` (`i < v.len`) | `A-buf-push-get-sum` | `R-buf-loop-le-len` |
| element-range ghost bound (R-Disjoint) | `A-disjoint-facts-spawn` | `R-disjoint-facts-unproved` |
| `add_proved` with one literal | `A-overflow-counter` | `R-overflow-unproved` |
| `sub_proved` with one literal | `A-overflow-shift-let-copy` | `R-type-range-sub-one` |
| `sub_proved` with two terms | `A-sub-proved-ordered` | `R-sub-proved-unordered` |
| `div_proved` nonzero divisor | `A-div-nonzero-else` | `R-div-zero-unproved` |
| `rem_proved` nonzero divisor | `A-rem-nonzero-guard` | `R-rem-zero-unproved` |
| remainder result `r < b` (clause 17) | `A-rem-fact-index` | `R-rem-fact-divisor-written` |
| signed `MIN / -1` | `A-div-signed-positive` | `R-div-signed-min` |
| R-EntryFact at a call | `A-entry-fact-call` | `R-entry-fact-unestablished` |
| R-Invariant at a write | `A-invariant-ring` | `R-invariant-write` |
| R-Disjoint between ranges | `A-disjoint-elements-spawn` | `R-disjoint-same-element-spawn` |
| kill: `&mut` taken | `A-fact-field-transient-mut` | `R-overflow-fact-mut-borrow` |
| kill: call footprint | `A-footprint-other-field` | `R-footprint-written-field` |
| kill: write through a borrow to an integer field | `A-fact-field-write-through-borrow` | `R-fact-field-assigned` |

#### W.2 Raw pointers and unsafe (M3; core.md R-UnsafeScope, R-UnsafeOpaque; decision 414)

#### W.3 Entry facts (M3; core.md R-EntryFact; decision 416)

#### W.4 `Buf` (M3; core.md R-UnsafeScope clause 6, R-EntryFact; decision 417)

#### W.5 Footprints (M3; core.md R-Footprint; decision 420)

#### W.6 Disjoint element borrows (M3; core.md R-Disjoint; decision 422)

#### W.7 `replace` (M3; decision 426)

#### W.8 Static initialisation (M3; core.md R-Init; decision 427)

#### W.9 Slices (M3; core.md R-UnsafeScope clause 7, R-Disjoint; decision 429)

#### W.10 Cross-thread fork-join over views (M3; core.md R-Spawn clause 14; decision 431)

#### W.11 Struct invariants (M3; core.md R-Invariant; decision 433)

#### W.12 Aliasing `&mut` parameters (M3; core.md R-Loan *Handing*, W-Type)

#### W.13 Closure summaries (M3; core.md W-ClosureBorrow; decision 435)

#### W.14 Integers: `Int`, conversions into and out of it, division (M3; core.md R-Convert, R-PanicSite; decision 445)

#### W.15 Bitwise operators and shifts (M3; core.md W-Type, R-PanicSite, R-OverflowFact; decision 446)

#### W.16 Compile-time values: `const` items (C1; core.md R-Comptime, W-Const; decisions 464-468)

A `const`'s initialiser is checked as a body under the compile-time root (`Alloc`/`Free` over `ct`, `Panic`) and run once on the interpreter; its value sizes `Bytes`, is a constant of the fact fragment and appears in the interface (systems.md §12.3). The rejects are static only: an unchecked run of a program whose `const` has no value is ill-formed.

#### W.17 Reflection and derived impls (C2; core.md R-Canon, R-Reflect, W-FieldLoop; decision 455)

A trait effect's `canon` table names the one handler serving it at a type, and `with h = canon E<τ̄>[c̄] { … }` installs it per use, checked as a `with` of the effect's derived trait bound. A handler with `T: reflect(B̄)` walks `T`'s variants and fields with `comptime for`, checked once over abstract field types and run from the frame's type arguments (systems.md §12.5). Rejects are static only unless they carry an `UNCHECKED` line.

#### W.18 First-class closures (core.md R-Dyn, R-FrameAlloc; decision 645)

`Box[r] dyn [mut] fn[c̄](τ̄) -> τ` boxes a closure literal with its captures by value; its capabilities are parameters supplied at each call (advrev2 findings 1 and 14).

#### W.19 `OnceCell` (M6; core.md R-UnsafeScope; systems.md §16.5; decision 1980)

The prelude's `OnceCell<T>` core (`once_new`, `once_try_set`, `once_set[p]`, `once_get`): set once, then read from any thread through the `Release`/`Acquire` edge of its state word.

#### W.20 `LockFreeMap` (M6; core.md R-UnsafeScope, W-ClosureBorrow; systems.md §6.2; decision 2280)

The prelude's lock-free map core (`lfm_new`, `lfm_pin`, `lfm_get`, `lfm_insert`, `lfm_remove`, `lfm_collect`, the key equality `KeyEq<K>`): a value is read only through the `MapGuard` a pin lends, and a removed node is freed two epochs after its unlink.

#### W.21 Floating point (roadmap "Next" 6.2; systems.md §1.7; core.md W-Type, R-Convert; decision 3863)

`f32` and `f64`: literals, the float built-ins (`fadd` … `ffrom_bits`), IEEE comparison and the float rows of R-Convert. Every operation is correctly rounded, so a case's outcome is the native one bit for bit; outcomes print floats as `float::display` lays them out. Rejects are static only.

#### W.22 Explicit SIMD (roadmap "Next" 6.4; systems.md §18; design decision 71; core.md R-IntLit, R-Convert, R-EntryFact, R-PanicSite; decision 3866)

`Simd[n] T` and `Mask[n] T`: the scalar built-ins on vectors lane by lane, comparisons to masks, selection, mask queries, pairwise reductions, lane access and loads and stores over slice views, proved by entry facts or panicking at `[p]`. Rejects are static only.

#### W.23 Over-aligned types (roadmap "Next" 6.4; systems.md §19; core.md W-Align; decisions 3876, 3877)

`align(N)` on struct and enum declarations: layouts, every storage keeping the alignment, `ptr_tag`'s free bits, and the literals W-Align rejects

#### W.24 Bit built-ins and hints (roadmap "Next" 6.4.3, 6.4.6; systems.md §1; core.md W-Type; decisions 3882, 3884)

Bit counts, byte swaps and rotations of fixed-width integers, scalar and lane-wise, `mask_count`, `spin_loop` and `select_unpredictable`

#### W.25 Inline arrays (roadmap 6.4.4; systems.md §22; core.md R-Array; decisions 4350–4369)

`Array[n] T`: the literal `[e1, …, en]`, `array_repeat`, the element built-ins in their `[p]` and proved forms, views as `&Slice[_] T`, kinds and destruction that follow the element, and the length and element bounds

#### W.26 Characters (systems.md §23; core.md R-Char, R-Convert, R-UnsafeScope; decisions 4890–4899)

`char`, a Unicode scalar value: literals and their parse errors, comparison, literal patterns, `from` and `try_from` to and from integers, frozen `const`s, `main`'s value, and `char_from_u32_unchecked` under `unsafe` with the `raw` monitor's check

#### W.27 Linked externs (research/ffi.md §11.3; core.md W-Link; decision 4965)

`extern "C" fn … with {} link "sym" { model }`: native code calls the C symbol, the checker and the interpreter judge and run the model; what W-Link admits (the C ABI, a declared empty row, a C identifier linked once, C-passable types).

#### W.28 Foreign effects (research/foreign-effects.md; core.md W-Root clause 6, W-Link clause 2; decision 5270)

A C library with authority is an effect whose `link` handler calls linked externs with a declared row: only the root installs it, supplying the effect to `main` natively, and the interpreter's root supplies the effect's `model` handler in its place; what the root can supply, and where a linked extern with authority may be called.

#### W.29 Unused capabilities (research/effect-bounds.md §5; core.md R-UnusedCap; decisions 5460–5461)

A capability parameter is authority every caller supplies and every bound holds, so a function, handler or root that declares one is either using it (its code names it, the check supplies it, or its signature needs it) or rejected, with a fix deleting it; a `pub fn` keeps one it will use later as `reserve`, whose interface already carries what a use adds.

### N. Core W v2 programs (M1 WP6; design §1.1, §1.2, §1.5, §12; decision 230)

End-to-end Core W v2 programs combining sums and `match` (WP2), fixed-width integers and `[p]` panic sites (WP2b), structured exits (WP3), type and effect parameters with capability-passed `Ord<T>`, `Option<T>`, `Result<T, E>` and `Throw<E>` (WP4), and region parameters, `heap`, `caller` and backed owners `arena[c]()` (WP5), together with their nearest reject variants.

### X. Frame allocation (core.md R-FrameAlloc; decisions 352-353)

Every continuation frame whose number is not static comes from a named `Alloc` capability: a task's from its table's backing allocator (`slots[c]()`), a frame of a suspending call cycle from the callee's `Alloc` parameter, a clause frame kept across a non-tail `resume` from the handler's `Δ_inst`. The interpreter keeps frames as data, so only the table cases have a monitor.

#### X.1 Task tables

#### X.2 Recursion through suspension

#### X.3 Non-tail `resume`

#### X.4 Non-tail `cancel`

A `cancel` is a drive: the cancelled body unwinds on the clause's frame, running its guards and crossed `finally`s there.

#### X.5 Deferred children

A `Spawn` handler's child may be deferred and start at a later suspension, where it may suspend in turn; its task frame comes from the first `Alloc` of the handler's `Δ_inst` (clause 11, decision 408).

### Y. Typed holes (core.md W-Hole; decision 359)

A hole `?h` stands for an expression still to write. The checker reports W-Hole at it with what it holds there, one note per fact: the expected type, the capabilities in scope, the live linear values and those needing drop; notes are not annotations, so `tests/cli/hole.check` pins them. Otherwise a hole types as its written type (or as anything), takes no edge, and the program checks as if it were filled. Unchecked, a run that reaches one is ill-formed.

### Z. Byte buffers (core.md §1; decision 389)

#### Z.1 Accepted programs

#### Z.2 Rejected programs

### I. Future cases (not in M0's exit criterion)

**A-migrate-affine** [After 1.0] ✅ R-Migrate(affine) is the program from R-migrate-local under `work_stealing(affine)`. `weir elaborate` shows `pin_here` after `Rc::new` and `unpin` after the last use of `c`. The monitor checks that the pin holds the task on the creating worker.

**R-spawn-affine-capture** [After 1.0] ❌ R-Spawn is R-spawn-capture-nosuspend under `work_stealing(affine)`. The affine policy does not relax initial dispatch.
