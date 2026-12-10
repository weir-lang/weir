# Iterator bench results

`bash bench/iter/run.sh` builds `chain.weir` (200 rounds of `(0..N + r).iter().map(|x| x *% x).filter(|x| *x % 3 == 0).wrapping_sum()`, `N` = 10⁶; the runs below were measured when this was `.sum()`, which then wrapped by the same `+%`), `hand.weir` (the same computation as a counted loop), the same pushed through three handler stages (`yield.weir`, `yield` a `tail` op; `yield_linear.weir`, a `linear` op whose clauses resume in tail position; `yield_held.weir`, whose sink holds the producer's continuation in a queue) and `rust/src/bin/chain.rs` (Rust's `(0..N + r).map(..).filter(..).sum()`, which wraps in a release build, built as bench/kernels' twins: LLVM -O2, one codegen unit, no LTO). All six print `outcome: value 3782079357544236062`.

**Code shape (2026-11-07, `weir build -O --emit-llvm bench/iter/chain.weir`).** Every adapter clause (`Map`, `Filter`, `RangeIter` `next`), closure `call`, `Step` and `Sum` clause is `define internal … alwaysinline`; every call in the IR is a direct `call @w.…`, none indirect; no allocator call appears. In the `-O` binary `main` calls only `weir_rt_init` and `weir_rt_out_int`: no `w.` function survives inlining.

**One build flag differs.** `weir build -O` passes clang `-falign-loops=64`; the Rust twin is built without it (rustc keeps LLVM's default loop alignment).

**`yield_task` ported to a `Pool` task (2026-12-07, round r13000).** The prelude's `Spawn` stack is retired (decision 12677), so no program has pending children and no perform checks for them: the measurement this program existed for, the cost of that check (the rows below, 3,467 M instructions against `yield_linear`'s 2,300 M), has no subject. `yield_task.weir` now runs the same pipeline in a task of a one-worker `std::task::Pool`, which measures what a pipeline costs inside a task. Built by `weir build -O` with the base binary of eda64c83a (release, `RUSTC_WRAPPER=`), `taskset -c 14 perf stat -r 3 -e instructions:u,cycles:u` on a shared host: the old file 3,467 M instructions, 734 M cycles; the port 2,300 M, 634 M; `yield_linear` 2,300 M, 634 M. A pipeline in a task costs what it costs in `main`. The rows below that name `yield_task` measured the old program.

**Quiet-host pass at 77cadf01f (2026-11-30, round r11011's tip; two passes of each form).** Binaries built by `weir build -O` with master 77cadf01f's `weir` (`cargo build --release --locked`, `RUSTC_WRAPPER=`; clang 23.1.5), the Rust twin as below (rustc 1.101.0-nightly 3e92e1a2d), same host, nothing else running. Unpinned: `bash bench/iter/run.sh` twice, load 1.1 and 1.0 at the start. Pinned: `taskset -c C perf stat -r 5 -e instructions:u,cycles:u` on cores 2 and 6, two rounds, load 1.1. The eight programs that share the pipeline print the same outcome; `task_park` prints its own.

| program | Minstr | Mcyc pinned (core 2, two rounds) | Mcyc pinned (core 6) | unpinned ms (two passes) | unpinned Mcyc |
|---|---|---|---|---|---|
| Weir `hand` | 2101 | 401 / 401 | 402 / 402 | 86.1 / 84.3 | 401 / 401 |
| Weir `chain` | 2201 | 563 / 560 | 567 / 570 | 116.8 / 117.5 | 560 / 564 |
| Weir `yield` (`tail`) | 2301 | 634 / 634 | 634 / 634 | 132.8 / 131.6 | 634 / 634 |
| Weir `yield_linear` (`linear`, in place) | 2301 | 638 / 640 | 634 / 634 | 132.7 / 131.9 | 634 / 634 |
| Rust `chain` | 2301 | 641 / 637 | 634 / 634 | 131.5 / 131.7 | 634 / 634 |
| Weir `yield_task` (`linear`, in a deferred child) | 3467 | 749 / 749 | 734 / 734 | 154.5 / 153.8 | 734 / 734 |
| Weir `yield_held` (`linear`, the sink holds `k`) | 8334 | 1682 / 1683 | 1631 / 1644 | 342.2 / 343.6 | 1606 / 1607 |
| Weir `yield_deep` (`yield_held`, two calls deeper) | 11401 | 2282 / 2272 | 2244 / 2230 | 479.8 / 480.2 | 2270 / 2271 |
| Weir `task_park` (a `Pool` task parking) | 1215 | 318 / 318 | 317 / 319 | 67.6 / 67.7 | 318 / 314 |

A `linear` `yield` whose clauses resume in tail position costs what the `tail` one and Rust's chain cost, instruction for instruction (28,803 M instructions and about 8,520 M cycles at f9b704b6, when each was a suspension). Where the sink holds the continuation, a pipeline of 2×10⁸ elements of which a third reach the sink costs 8,334 M instructions and 1,606 to 1,683 M cycles, 2.5 to 2.7 times the chain (11,802 M and about 2,570 M before the frames kept only what a resume reads). The pull chain is 0.88 to 0.90 times Rust's cycles pinned and 0.88 to 0.89 unpinned, as on 2026-11-29.

**Pass at 28320bff8 against its base 5d91df76e (2026-11-30, round r11011), after a suspension's frames keep only what a resume reads (docs/core.md §1.3, decisions 11342–11344).** A call-area frame's address is taken again at the caller's resume rather than kept, a suspension writes its request through a pointer it does not keep, a frame a call starts begins without its state, and a frame with one resume point and only such starts keeps none. New rows: `yield_deep.weir` (`yield_held` with the producer two calls deeper, the same outcome) and `task_park.weir` (a one-worker `std::task::Pool` task parking on `yield_now` two calls deep, 2 million times, its own outcome). Binaries built by `weir build -O` with the base's and the tip's release `weir` (`cargo build --release --locked`, `RUSTC_WRAPPER=`, `CARGO_INCREMENTAL=0`; clang 23.1.5); `taskset -c 3 perf stat -r 5 -e instructions:u,cycles:u`, base and tip of each row in the same minute, two rounds, on a shared host at load 18–20 (cycles stand beside that load; the two rounds' cycles shown). Each prints the same outcome at the base and the tip; `hand`, `chain`, `yield`, `yield_linear` and `yield_task` are byte-identical binaries at the two, as are decision 10980's probes `rec`, `deep2`, `chain1` and `chain16` (spikes/r10927-perfyield: 0.31 M, 642.0 M, 0.31 M, 0.31 M instructions); examples/stream.weir is 0.32 M at both. The Rust twin was not rebuilt.

| program | Minstr base | Minstr tip | Mcyc base | Mcyc tip |
|---|---|---|---|---|
| Weir `hand` | 2101 | 2101 | 402 / 403 | 402 / 403 |
| Weir `chain` | 2201 | 2201 | 556 / 557 | 560 / 560 |
| Weir `yield` (`tail`) | 2301 | 2301 | 635 / 635 | 634 / 636 |
| Weir `yield_linear` (`linear`, in place) | 2301 | 2301 | 635 / 635 | 634 / 634 |
| Weir `yield_held` (`linear`, the sink holds `k`) | 11802 | 8334 | 2581 / 2555 | 1642 / 1671 |
| Weir `yield_deep` (`yield_held`, two calls deeper) | 19869 | 11401 | 4506 / 4398 | 2235 / 2233 |
| Weir `yield_task` (`linear`, in a deferred child) | 3467 | 3467 | 735 / 739 | 736 / 739 |
| Weir `task_park` (a `Pool` task parking) | 1296 | 1215 | 346 / 347 | 323 / 319 |

`yield_held` keeps a true suspension per element divisible by three: at the base each one stored and each resume loaded a frame pointer per frame between the sink's body and the perform (the two in-place stages' `with` bodies, `produce` and its two in-place clause frames), a dependent load then a state load and branch each, and the suspending perform reloaded the `with` frame pointer before each store; at the tip the frames between keep no state and no pointer, and LLVM inlines `produce` into the drive's loop. What is left per element is mostly the clause frames' starts writing parameters their resumes never read. `task_park`'s cost is the pool's runtime (its ready queue and slot table), of which the frames are a small part.

**Pass at f0937def9 against its base fe133d49e (2026-11-29, round r11011), after a clause runs in place in a program that installs a `Spawn` handler (docs/core.md §1.3, decision 11130).** `yield_task.weir` runs `yield_linear`'s pipeline in a deferred child of a `NurseryOn` (a std::task `Pool` installs no `Spawn` handler, so a pipeline in a pool's task already ran in place: 2,300 M instructions at the base). Binaries built by `weir build -O` with the base's and the tip's release `weir`; `taskset -c 3 perf stat -r 5 -e instructions:u,cycles:u`, base and tip in the same minute, on a shared host at load 21 (cycles stand beside that load). Both print the same outcome; `chain`, `hand`, `yield`, `yield_linear` and `yield_held` are byte-identical binaries at the two.

| program | Minstr base | Minstr tip | Mcyc base | Mcyc tip |
|---|---|---|---|---|
| Weir `yield_task` (`linear`, in a deferred child) | 92610 | 3467 | 30720 | 738 |

At the base each of the pipeline's performs suspended and first offered pending children a start under the runtime's lock; at the tip each is the in-place call `yield_linear`'s is, after an inline test of the module's count of pending records where none pends, whose 1,167 M instructions over `yield_linear`'s are those tests.

**Pass at 4d619d7be against its base 13cf474b1 (2026-11-29, round r11011), after a tail-resumptive `linear` or `once` clause runs in place (docs/core.md §1.3, decision 11020).** Binaries built by `weir build -O` with the base's and the tip's release `weir` (`cargo build --release --locked`, `RUSTC_WRAPPER=`; clang 23.1.5; the Rust twin as below). Pinned: `taskset -c 2 perf stat -r 5 -e instructions:u,cycles:u`, the base and the tip of each row in the same minute, on a shared host at load 2.0 (cycles stand beside that load; instructions are the number of record). Every program prints the same outcome at the base and the tip, and `chain`, `hand` and `yield` are byte-identical binaries at the two.

| program | Minstr base | Minstr tip | Mcyc base | Mcyc tip |
|---|---|---|---|---|
| Weir `hand` | 2100 | 2100 | 405 | 404 |
| Weir `chain` | 2200 | 2200 | 555 | 555 |
| Weir `yield` (`tail`) | 2300 | 2300 | 636 | 636 |
| Rust `chain` | 2300 | 2300 | 633 | 633 |
| Weir `yield_linear` (`linear`, in place) | 28803 | 2300 | 8573 | 633 |
| Weir `yield_held` (`linear`, the sink holds `k`) | 29069 | 11801 | 8852 | 2554 |

`yield_linear` now costs `yield`'s instructions (2,300,545,961 against 2,300,545,964, `perf stat -r 5`, same minute): each clause names its continuation only to resume it in tail position, so each perform is the call a `tail` clause's is, and the IR differs from `yield`'s in two `ret`s. `yield_held` keeps a true suspension on record: per element the producer and the two stages above the sink (which run in place) suspend to the sink's `with`, whose clause pushes the continuation, pops it and resumes it; at the base all three stages suspended, as `yield_linear` did.

**Release pass at f9b704b6 (2026-11-29; two passes of each form), after direct resumption was limited to chains that reach a recursion.** Binaries built from master f9b704b6 as in the pass below (`cargo build --release --locked`, `RUSTC_WRAPPER=`; clang 23.1.5; rustc 1.101.0-nightly 3e92e1a2d), same host and governor, nothing else running. Unpinned: `bash bench/iter/run.sh` twice, load 1.2 and 1.2 at the start. Pinned: `taskset -c C perf stat -r 5 -e instructions:u,cycles:u` on cores 2 and 6, two rounds, load 1.1. All five programs print the same outcome.

| program | Minstr | Mcyc pinned (core 2, two rounds) | Mcyc pinned (core 6) | unpinned ms (two passes) | unpinned Mcyc |
|---|---|---|---|---|---|
| Weir `hand` | 2101 | 402 / 402 | 401 / 401 | 86.6 / 84.3 | 401 / 401 |
| Weir `chain` | 2201 | 562 / 561 | 575 / 569 | 118.7 / 117.5 | 559 / 562 |
| Weir `yield` (`tail`) | 2301 | 634 / 634 | 634 / 634 | 132.8 / 132.4 | 634 / 634 |
| Rust `chain` | 2301 | 634 / 634 | 634 / 634 | 134.2 / 132.0 | 634 / 634 |
| Weir `yield_linear` (`linear`) | 28803 | 8528 / 8520 | 8511 / 8547 | 1805.4 / 1808.3 | 8522 / 8523 |

`linear` `yield` is back to 28,803 M instructions and 8,511–8,547 M cycles, 13.4–13.5× Rust's chain (12.5× on 2026-11-08, 25× in the pass below). The doubling was direct resumption (`frame::Direct`, built for a recursion of forwarding calls: an even/odd recursion 4,000 deep takes 1.6 M cycles with it and 155 M without) applied to every chain of forwarding calls: each suspension then wrote two thread-locals and each resume was an indirect call, so LLVM no longer inlined the producer's step into the drive loop. It now applies only to a chain that can reach a recursion; this pipeline's binary is the one the compiler emits with it switched off. The 8% left over 2026-11-08's 7,909 M (2,600 M instructions) is not traced. The pull chain is 0.88–0.91× Rust's cycles pinned and 0.88–0.89× unpinned; the other rows are unchanged.

**Release pass at a348fd881 (2026-11-28; two passes of each form).** Binaries built from master a348fd881 (`cargo build --release --locked`, `RUSTC_WRAPPER=`; `weir build -O` with clang 23.1.5), the Rust twin with rustc 1.101.0-nightly 3e92e1a2d 2026-11-01 (cargo 31d3246e0; no dependencies), Linux 7.3.6-3-cachyos, `performance` governor, nothing else of the round running. Unpinned: `bash bench/iter/run.sh` twice, load 1.7 and 1.3 at the start (its gate of 4). Pinned: `taskset -c C perf stat -r 5 -e instructions:u,cycles:u` on cores 2 and 6, two rounds, load 1.0–1.1. All five programs print the same outcome. `main` of the `-O` chain binary still calls only `weir_rt_init` and `weir_rt_out_int`; the IR has no indirect call and no allocator call.

| program | Minstr | Mcyc pinned (core 2, two rounds) | Mcyc pinned (core 6) | ms pinned (core 2) | unpinned ms (two passes) | unpinned Mcyc |
|---|---|---|---|---|---|---|
| Weir `hand` | 2101 | 401 / 401 | 402 / 401 | 84.3 / 83.7 | 85.2 / 84.2 | 401 / 401 |
| Weir `chain` | 2201 | 562 / 559 | 565 / 567 | 117.1 / 115.5 | 117.0 / 116.0 | 557 / 558 |
| Weir `yield` (`tail`) | 2301 | 634 / 634 | 634 / 634 | 132.3 / 130.7 | 131.8 / 131.8 | 634 / 634 |
| Rust `chain` | 2301 | 634 / 634 | 634 / 634 | 132.2 / 131.0 | 133.6 / 132.6 | 634 / 634 |
| Weir `yield_linear` (`linear`) | 40738 | 16907 / 16073 | 15885 / 16285 | 3569 / 3372 | 3393 / 3380 | 16061 / 16092 |

The pull chain is 0.88–0.89× Rust's cycles pinned (0.85× on 2026-11-08) and 0.88× unpinned (1.02× then, at load 2.1); it is 1.40× the hand loop. `tail` `yield` still costs exactly what Rust's chain costs. `linear` `yield` went from 26,203 M instructions and 7,909 M cycles to 40,738 M and 15,900–16,900 M: twice as slow, 25× Rust's chain (12.5× on 2026-11-08). Its spread between runs is 1–2%, so the doubling is real; its cause is not bisected here.

**Pinned pass on a quiet host (2026-11-08, master 8a452273 binaries of f7df674f code, load 0.5; `perf stat -r 5`, pinned with `taskset`, cores 2 and 6 agreeing within 1%).** A pinned pass at 07:48 (load 2.8, `just deep` running) gave 649/646/723 M cycles for chain/hand/Rust: the pinned core's SMT sibling was busy, and those numbers are withdrawn. With the host quiet:

| program | Minstr | Mcyc (core 2) | ms (core 2) |
|---|---|---|---|
| Weir `hand` (counted loop) | 2101 | 401 | 84.6 |
| Weir `chain` (pull: adapters and closures) | 2201 | 542 | 114.0 |
| Weir `yield` (push: `tail` op `yield`, three handler stages) | 2301 | 634 | 133.0 |
| Rust `chain` | 2301 | 634 | 133.0 |
| Weir `yield_linear` (push: `linear` op `yield`) | 26203 | 7909 | 1678.0 |

The pull chain is 0.85× Rust's iterator chain in cycles and 1.35× the hand loop: LLVM vectorises the hand loop's square-and-filter and not the chain's. A `tail` `yield` through three handler stages costs what Rust's chain costs, instruction for instruction. A `linear` `yield`, which suspends the producer per element, costs 12.5× (`docs/research/iterators.md` §5.1 item 5).

**Earlier unpinned pass (2026-11-08, master 9b10fa7e, load 2.1; hyperfine medians of 15 runs after 3 warmups, user instructions and cycles in millions; Weir binaries run with `--report`, decision 4210).**

| program | ms | Minstr | Mcyc |
|---|---|---|---|
| Weir `chain` (adapters and closures) | 141.4 | 2200 | 644 |
| Weir `hand` (counted loop) | 138.7 | 2100 | 634 |
| Rust `chain` | 139.1 | 2301 | 634 |

The adapter chain costs 1.6% more cycles than the hand loop and matches Rust's iterator chain (1.02× wall, 0.96× instructions).
