# The Lean model of Weir's checker

This directory is a Lean 4 development (toolchain in `lean-toolchain`) about **Kernel W**, a fragment of Core W, the explicit language `weir check` judges. It holds a small-step semantics of the fragment, a transcription of the checker for it, and machine-checked proofs that programs the checker accepts never reach a state a dynamic monitor would flag. This page says what is proved, under which hypotheses, and what is not. The full account, with the fragment's grammar, is [docs/core.md §9](../docs/core.md).

## What Kernel W is

Kernel W is the part of Core W the model can express: effects, handlers and control kinds (`tail`, `fallible`, `raise`, `terminal`, `linear`, `once`), `with` and `finally`, `resume` and `cancel`, aborts and `on_abort` guards, linear and must-destroy values, structs and enums, shared and `&mut` borrows, handler state and receiver loans, generic functions, heap boxes, arenas and pools. The corpus cases inside it are pinned in `inside.txt`; [docs/guarantees.md](../docs/guarantees.md) counts them, per monitor, and says which theorem reaches each. Callbacks and envelopes, migration, spawning, region parameters, aliases and rows are not modelled, so nothing here speaks about concurrency or the real-time profile.

Four objects matter:

| Object | File | What it is |
|---|---|---|
| `step : State → Step` | `KW/Semantics.lean` | the semantics: a total machine transcribed from the reference interpreter (`src/interp.rs`), whose **stuck** states are exactly the interpreter's monitor violations (use after move, a leaked linear value, a dangling borrow, a re-entered handler, …) |
| `KW.check` | `KW/Check.lean` | a transcription of `weir check` for the fragment: it returns the same (rule, line) diagnostics |
| `check₂` | `KW/W2.lean` | a second, simpler, syntax-directed checker the proofs are carried out on; it takes a certificate `C` (the bounds `KW.check` inferred) |
| sub-fragments W₂ ⊂ W₃ ⊂ W₄, WR | `KW/W2.lean`, `KW/W3.lean`, `KW/W4.lean`, `KW/WR.lean` | W₂: `with`, aborts, guards, linear values, no borrows; W₃ adds suspension (`linear`/`once` clauses that `resume` or `cancel`); W₄ adds handler state, borrows and struct fields as data (`W4.fieldsF`: literals, copy field reads, destruction reaching fields; no drop glue on a struct with fields); WR is W₂'s shape plus struct fields, boxes and arena owners |

## What is proved

The property is `NeverStuck p` (`KW/Soundness/Defs.lean:92`): no state reachable from `main`'s initial state, on any path of choices and for any amount of fuel, steps to a stuck state. A stuck state is a monitor's violation. The machine has two other ends that are not stuck and that no theorem here excludes: an ill-formed one (`Step.illFormed`: a store lookup that finds nothing, an operand of the wrong shape, a place that is none; `wp_ill` in `KW/Soundness/Wp.lean` holds trivially) and an inconclusive one (a reference cycle, which the interpreter follows until its fuel runs out). The goal for the whole fragment is `KernelSound := ∀ p, check p = [] → NeverStuck p` (`Defs.lean:98`); it is proved on part of it.

1. **Soundness of `check₂` on W₂ ∪ W₃ ∪ W₄.** `w4_sound` (`KW/Soundness/Step.lean:1002`): if `check₂ p C = true` for some certificate `C` and `p` is in the fragment `W4.inW4`, then `NeverStuck p`. `w2_sound` (`Step.lean:607`) and `w3_sound` (`Step.lean:620`) are the same statement on W₂ and W₃. All are instances of `frag_sound` (`Step.lean:568`).
2. **Progress and preservation in one step.** `wf_step_loan` (`Step.lean:995`): on a W₄ program, a well-typed machine state (`WfState p C s`) does not step to a stuck state, and whatever it steps to is well typed again. This is the lemma the soundness theorems iterate.
3. **The shipped checker's transcription is sound on W₂ ∪ W₃.** `kw_check_sound_W3` (`KW/Refine/Top.lean:54`): if `KW.check p = []` (the transcription accepts `p`), `p` is in W₂ or W₃, and the side conditions below hold, then `NeverStuck p`. It is obtained from the refinement `check_refines_check₂_W3` (`Top.lean:25`: whatever `KW.check` accepts, `check₂` accepts under some certificate) and theorem 1. `kw_check_sound` (`Top.lean:45`) is the W₂ case.

### The hypotheses of theorem 3

| Hypothesis | Where | Meaning |
|---|---|---|
| `FragW3 p` | `KW/Refine/FragFacts.lean:22` | `p` is inside W₂ or W₃ |
| `W3.ContSyn p` | `KW/W3.lean:162` | in every suspending clause, the continuation binder is used only by `resume` and `cancel`. `weir check` also accepts moving it like any linear value (`let j = k;` before a `terminal` op); `check₂` never reads a continuation as a value, so such programs are outside the theorem |
| `W3.CancelLive p` | `KW/W3.lean:191` | a clause that contains `cancel` can reach it: nothing of type `!` (a call, a `with`, a perform, `abort`) comes before it. `check₂` asks a cancelling clause's `with` for a `()` answer syntactically; `weir check` asks only where the `cancel` is live |
| `FuelOK p` | `KW/Refine/SimDefs.lean:1669` | every function, clause and glue body is shallow enough that the model's checker, which recurses on fuel to stay total, does not run out (`3 · depth + 20 < Check.fuel`) |
| `∃ K, Converged p K` | `KW/Refine/Bridge.lean:385` | the checker's rounds of summary inference, from the declared bounds, reach a fixpoint within its round limit; where they repeat a state, the model starts them over from narrower bounds (`settle`), and the theorem says nothing of what it then accepts |
| `(rootsOf p).length ≤ Check.maxInsts` | `Top.lean:57` | the program has no more code units than the model's instance limit |
| `∀ K, Converged p K → CallsPause p K` | `KW/Refine/ConsSDefs.lean:33` | every function may pause through each op of its capabilities that its settled bounds let suspend. `KW.check`, as `weir check`, counts a call's S edge only through the ops the callee pauses through (R-Call clause 2); `check₂` counts one for every such op of the callee's bounds, so it refuses programs where the two differ |
| `SynOK p` | `KW/Refine/SimDefs.lean:701` | no binder is named `self`, and in `x on_abort { g }` the guarded `x` names no local `g` names and carries no `on_abort` of its own: the model does not simulate a guard run after another guard |
| `FnNames p`, `HandlerSelf p` | `KW/Refine/UnitsSide.lean:21`, `KW/Refine/UnitsBounds.lean:25` | no parameter or capability is named `self`, which `weir`'s parser reserves |
| `RootStd p` | `KW/Refine/UnitsBounds.lean:18` | the program declares the root effects `main` takes as `weir`'s prelude does |

`ContSyn`, `CancelLive`, `CallsPause` and `SynOK`'s guard condition exclude programs `weir check` accepts; the first two hold vacuously on W₂. The others are bounds of the model's total functions or facts the real parser and prelude establish.

## What is not proved

- **Refinement on W₄.** `KW.check` is not yet proved to refine `check₂` beyond W₃. The work is in progress on a sub-fragment of W₄ that holds 215 corpus cases (88 of them accepted) and has no struct fields (`FragW4R`, `KW/Refine/FragFacts.lean:27`); until it lands, soundness on W₄ is about `check₂` only, and `KW.check`'s agreement with it there is tested, not proved.
- **Regions.** Soundness on Kernel WR (boxes, arena owners, and drop glue on a struct with fields, which W₄ leaves out) is stated (`WRSound`, `KW/Soundness/WRClaim.lean:19`) and not proved. Tracked arenas, pools and generic functions are in `KW.check` and the semantics, with no theorem.
- **Exclusivity of `&mut`.** Every borrow, and every copy of an `&mut`, carries a fresh provenance tag, a child of the tag of the borrow it was taken through (`KW/Semantics.lean` `epochOf`, `copyV`). Over those tags `ExclInvExcl` (`KW/Excl.lean`) states that every live borrow overlapping a live `&mut` was taken through it or is one it was taken through, and that every write to its place since it was taken went through it. The store the configuration typing reads now carries the tags, and `ConfigX` (`KW/Excl.lean`) states the typing with this invariant over the running context's live borrows; it is proved of the initial state only, so no theorem says it holds after a step.
- **Ill-formed and inconclusive ends.** `NeverStuck` says no monitor fires; it does not say an accepted program's run never ends `illFormed` or `inconclusive`. That the machine and the interpreter end alike on the cases inside the fragment is tested (`just model-diff` compares run results), not proved.
- **The rest of Kernel W**, and everything outside it: callbacks, envelopes, migration, spawning and data-race freedom, retirement, rows and the real-time profile, `unsafe` code.
- **`weir check` itself.** The theorems are about `KW.check`, a Lean transcription. The link to the Rust checker is a differential test, not a proof: `just model-diff` (`diff.sh`) runs every corpus and surface-suite case inside the fragment through both and fails on any difference in verdict, (rule, line) set or run result, and `just model-gen-diff` does the same over generated programs.
- **Elaboration and the native backend.** Nothing is proved about the surface language's elaboration to Core W, about the Rust interpreter (the semantics is a transcription of it), or about `weir build`'s lowering to LLVM; the native backend is tested against the interpreter (`tests/native.rs`).

So a proof here is evidence that the *rules* of the fragment are sound and that the checker's algorithm, as transcribed, implements them on W₂ ∪ W₃. It is not a verified compiler.

## Building and auditing

```sh
just model          # from the repository root: lake build KW kw, then fails on any `sorry`
just model-diff     # the model against `weir` over the corpus and surface cases inside the fragment
```

Lean is installed through elan (`~/.elan/bin`); `just model` puts it on `PATH`. A cold build took 69 minutes of wall time and 113 CPU-minutes on four cores (at `5975f758c`, docs/research/per-borrow-tags.md §4), and its largest `lean` process peaks at 6.8 GB; Lake's artifact cache makes later builds restore in seconds.

The development uses no `sorry` and no axiom beyond Lean's three (`propext`, `Classical.choice`, `Quot.sound`). The audit is in the sources: `KW/Soundness.lean` and the end of `KW/Refine/Top.lean` hold a `#print axioms` for each theorem named above under `#guard_msgs`, so the build fails if a theorem comes to depend on anything else.

`kw` (`Main.lean`) is the executable the differential test drives: it reads a program as JSON from `weir kernel file.w` and prints the model's verdict, its run, and for each proof level whether `check₂` accepts.

## Certifying one program

`just certify file.w` (or `.weir`) runs `check₂` as a certificate validator: `weir kernel` exports the program, `kw --certify` builds the certificate from `KW.check`'s inferred bounds and prints `certified: <fragment> (<theorem>)` when the program is in W₂, W₃ or W₄ and `check₂` accepts it under that certificate, else `not certified: <first reason>`. `certify_sound` (`KW/Soundness/Certify.lean`) proves that a certified program is `NeverStuck` with no other hypothesis: the certificate is only proposed by `KW.check`, so a certified verdict does not rest on `weir check`, on `KW.check`, or on theorem 3's side conditions.
