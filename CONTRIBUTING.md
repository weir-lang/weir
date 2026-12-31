# Contributing to Weir

Thank you for looking. Weir is young: 0.x releases change syntax, rules and the standard library freely, and each migrates every program in the repository. That makes it a good time to shape it.

## What you need

- **Linux** for the full suites. On **macOS 13+ (Intel or Apple Silicon)**, follow README.md “macOS” and run `cargo +stable test --locked --profile gate --test macos --test rt_dev` for the native port.
- **Rust through [rustup](https://rustup.rs)**, which reads `rust-toolchain.toml` and fetches the pinned nightly on the first build.
- **clang 23.1 or newer**, for the tests that build native binaries (`WEIR_CLANG` names another clang; README.md "Install").
- **[just](https://github.com/casey/just)** and **python3**, for the recipes and the doc lint.

A first pull request needs no clang: the corpus, its surface transcriptions and the spec checks run on the checker and the interpreter alone.

```sh
cargo test --test corpus --test surface --test spec
```

## Building

```sh
cargo build --release          # target/release/weir; `release` is the edit-loop build (.cargo/config.toml)
cargo test --test corpus       # one suite; `just quick` runs the edit-loop set
```

rustup reads `rust-toolchain.toml` and fetches the pinned nightly on the first build. The nightly is there for test tooling only (the libtest flags the mutation driver, `just weir-mutants`, passes): the crate builds on stable 1.98 or newer and uses no feature gate (`just stable` checks it). The commands are run through [just](https://github.com/casey/just); every recipe is a few lines of `justfile`, so you can also run its commands by hand. [docs/commands.md](docs/commands.md) lists every command, flag, exit code and environment variable; [docs/architecture.md](docs/architecture.md) says where the code lives.

## Test tiers

Each check lives in the cheapest tier that still catches what it is for.

| Tier | When | What it runs | What it needs |
|---|---|---|---|
| `just quick [pat…]` | after every edit (about 2.5 min after the build) | the corpus, the surface corpus, spec, examples (docs, tutorial, this repository's README), CLI, formatter, law tests, a 600-program generator sweep, a 1000-mutant fuzzer smoke, docs/guarantees.md's generated numbers and the counts and links of README.md, CHANGELOG.md and docs/roadmap.md (`python3 scripts/guarantees.py --write` rewrites the counts); with patterns, only the corpus cases whose name contains one | Linux, rustup, `just`, `python3`, clang 23 or newer (one CLI test builds natively; README.md "Install") |
| `just check` | before a batch of changes lands on master | `quick`'s suites and every other one (native, explain, trace, roundtrip, metamorphic, LSP, incremental, …), `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`, the stable build, a 6000-program release sweep, a fixed set of 130000 fuzzer mutants, the Lean proofs, `just model-diff` (the Lean model's checker against `weir check` on every corpus case inside its fragment) | as `quick`, plus `node` (the playground's page-state tests), a stable toolchain, Lean through [elan](https://github.com/leanprover/elan) in `~/.elan` (`just model`), a kernel that allows io_uring and a clang that links `-fsanitize=thread` (else `WEIR_ALLOW_NO_URING=1`, `WEIR_ALLOW_NO_TSAN=1`, which skip those parts out loud) |
| `just deep <base> [seed]` | in the background on master (`just background`, at idle priority in a worktree of its own, on an idle host or overnight); it never blocks a landing, and its findings are filed as test gaps | `check`, then mutants on everything changed since `base`, a 100000-program sweep, ten minutes of the mutation fuzzer on a fresh seed, a minute of every AFL target, the playground's wasm engine against the CLI, the native and model differentials over generated programs | as `check`, plus [cargo-mutants](https://mutants.rs), [cargo-afl](https://github.com/rust-fuzz/afl.rs) ≥ 0.18 with its runtime built for the pinned nightly ([fuzz/README.md](fuzz/README.md); `WEIR_ALLOW_NO_AFL=1` skips it), the `wasm32-unknown-unknown` target |

A pull request should pass `just quick`, `cargo fmt --check` and `cargo clippy --all-targets -- -D warnings`, plus the suites its change touches (`cargo test --test native` for the compiler, `cargo test --test lsp` for the language server). CI (`.github/workflows/ci.yml`) runs `just quick`, fmt and clippy, the native suite, the build on stable and on the oldest supported Rust, the tools and native smoke tests on Intel and Apple Silicon Macs, a type-check for Windows, and the Lean model. `check` and the landing gate (`just land`: format, lints, the build, the re-blessing, every test binary and the differentials the change touches) need a large machine, so they run on the maintainer's host as changes land; `deep`, mutation testing and the long fuzzer runs take hours and run in the background on master afterwards (`just background`), never blocking a landing: a pull request that is green in CI can still come back with a finding from any of those.

## Where to start

- **The standard library, in Weir.** `std/` is ordinary Weir: `std/map.weir`, `std/deque.weir`, `std/net.weir`, `std/sim.weir` and the rest, each with a committed interface file (`.iface`, rewritten by `weir interface --bless std/<module>.weir`). Only the modules `std/weir.pkg` lists (`buf`, `cell`, `deque`, `heap`, …) may use `unsafe`, so a new module is safe code the checker judges like any other. A module is embedded by one `include_str!` line in `src/stdlib.rs`, tested by programs in `tests/std/` whose closing `//> ` lines are their expected output (`cargo test --test std`), and taught by tutorial lesson 21. The issues labelled `std` sketch the modules wanted.
- **Editors and tooling.** `weir lsp` speaks the Language Server Protocol over stdio. `editors/` holds a Neovim runtime directory, a VS Code extension folder, a tree-sitter grammar (`editors/tree-sitter-weir/`) and the Helix entries wired to it; Zed has no extension yet (`editors/zed/README.md` says what one needs), and neither the VS Code extension nor the grammar is published. The keyword and built-in lists are in `editors/nvim/syntax/weir.vim` and `playground/web/highlight.js`, and the grammar itself in [docs/reference.md](docs/reference.md).
- **Corpus cases.** The corpus is the test suite: `tests/corpus/{accept,reject}/*.w` in Core W, the explicit language every program elaborates to ([docs/syntax.md](docs/syntax.md)), and their surface transcriptions in `tests/surface/`. A case that pins a behaviour nothing else pins is a contribution on its own; [tests/corpus/README.md](tests/corpus/README.md) has the file format.
- **Documentation.** [docs/tutorial.md](docs/tutorial.md) is where newcomers learn the language; an explanation that did not work for you is a bug worth an issue. Every program in it is followed by its exact output, which `cargo test --test examples` checks.

## How a change is shaped here

These are the project's invariants; code comments and docs cite them as "CONTRIBUTING.md invariant N".

1. **The corpus is the oracle.** Every change to what the checker accepts or what a run-time monitor catches lands with corpus cases: an accept case, or a reject case naming the exact set of (rule, line) pairs it reports, and, when the rule protects a run-time property, the monitor that catches the bug when the checker is skipped (`//~ UNCHECKED violation <monitor>`). [docs/corpus.md](docs/corpus.md) is generated from the cases' headers (`WEIR_BLESS=1 cargo test --test spec`).
2. **A monitor firing on a checker-accepted program is a soundness bug**, never a test to adjust; "The soundness challenge" below says what counts, and the one exception by design.
3. **Verdict changes name their cause.** Why something changed, and which cases it moved, is a numbered entry in the maintainers' decision log. Describe the decision in your pull request; a maintainer numbers it when it lands. Code comments and docs cite entries by number ("decision 4571"). The log is kept outside this repository, with the rest of the working records of the agents that build Weir, so a number is a provenance tag and the text around it states what holds; citations of rounds (`r9800`), `docs/research/`, `spikes/`, `docs/process.md`, `docs/worklist.md` or `docs/backlog.md` point into the same records.
4. **Spec and implementation change together.** A rule's motivation lives in [docs/design.md](docs/design.md), its text in [docs/core.md](docs/core.md) under an `R-Name` that the code's diagnostics, the corpus and the docs use identically, and its implementation in `src/check/`. A change to what the language accepts touches all of them, and every program it affects is migrated in the same change (corpus, examples, tutorial, docs/core-examples.md, the playground).
5. **New layers are drafted before they are built**: a feature whose soundness rests on an unwritten design starts as a draft in [docs/systems.md](docs/systems.md), with rule names and corpus sketches, before code. Open an issue first for anything that adds a rule or a construct.

## How this project is built

Most of the code and documentation in this repository is written by coding agents (large language models driving an editor and a shell), directed and reviewed by the maintainer. That is how one person built a checker, an interpreter, a native compiler, a standard library and a proof model, and it is why so much of the repository is machinery for checking work rather than trusting it:

- the **corpus** pins every verdict of the checker, with the rule and line of each rejection;
- the interpreter's **monitors** catch at run time what the checker claims to rule out, so the two are checked against each other;
- the **generator and the fuzzers** write programs nobody thought of and run them under the monitors;
- **mutation testing** edits the checker itself and fails when no test notices;
- the **Lean model** proves part of the checker sound, and is held to the checker's verdicts case by case.

None of this makes the code correct. It makes wrong code likely to be found, whoever or whatever wrote it, and "The soundness challenge" below asks you to find what it missed.

The agents' own configuration and working records (their session rules, the decision log, retrospectives, research briefs and spike experiments) live in a separate repository the maintainer keeps private; what they settled is stated in the docs here.

Contributions written with an agent are welcome on the same terms as any other: you have read the change, it passes the checks above, and you can answer for it in review.

## Governance

Weir has one maintainer, [@fbernier](https://github.com/fbernier), who decides what is merged and where the language goes. A change to the design (a rule, a construct, syntax, a std interface) starts as an issue, before code, so the decision is made once and in the open; bug fixes, corpus cases and documentation can come straight as pull requests. Every decision that changes behaviour is logged with its reason (invariant 3), and [docs/roadmap.md](docs/roadmap.md) says what comes next. Security reports: [SECURITY.md](SECURITY.md).

## Reporting a bug

Open a "Bug" issue with the smallest program that shows it, the command you ran and what it printed, and the output of `weir --version`; for a native binary also `"${WEIR_CLANG:-clang}" --version` and the OS and architecture (`uname -srm`). A checker-accepted program on which a monitor fires is a soundness hole, reported as the next section says.

## The soundness challenge

Weir's claim is that a program the checker accepts never trips one of the interpreter's run-time monitors: no use after free, no continuation resumed twice, no data race, no linear value dropped, no operation performed without the capability that authorises it ([docs/core.md](docs/core.md) §8 names each monitor and the rules that keep it quiet). **A monitor firing on a checker-accepted program is a soundness bug** (invariant 2), and finding one is the most valuable contribution there is. Part of the argument is proved in Lean ([docs/guarantees.md](docs/guarantees.md) says which part); the rest is defended by the corpus, generators and fuzzers below, and by you.

The holes found and closed before 0.1 are listed in [docs/roadmap.md](docs/roadmap.md#soundness-holes-found-and-closed-before-01), grouped by what found each (the fuzzers, mutation testing, scripted hunts, outside test suites and authors, review, the proofs): those shapes have been tried, and their neighbours are where to start.

### What counts

A program, surface (`.weir`) or Core W (`.w`), such that

1. `weir check file` prints `ok` (exit 0), and
2. `weir run file`, or one path of `weir explore file`, ends in `violation[<monitor>]` (exit 3), or in `ill-formed` (the program reached a construct that is not well-formed Core W, which no checked program may do).

One exception, by design (decision 65): two monitors check the obligations of `unsafe` code, and each names in its report whose obligation a violation is. A `raw` violation in a program with its own `unsafe` block is a bug in that block, and so is a `noalias` violation whose route went through a raw-pointer built-in that the program's own file calls (a borrow made by `ptr_ref`, `ptr_mut`, `ptr_slice` or `ptr_slice_mut`, or a `ptr_read`, `ptr_write`, `ptr_copy` or `ptr_move` through a pointer that came from a borrow; [docs/core.md](docs/core.md) §8.24, "Whose obligation"). A violation of either reached from safe code through std's API is std's bug, and it counts.

Also wanted, under their own labels: a native binary (`weir build`) of an accepted program that crashes, races under `--tsan`, or ends differently from `weir run` on the same schedule; a checker crash (`weir: internal error at …`, exit 101); a correct program the checker rejects with a wrong or unhelpful reason. `inconclusive` (fuel, depth or memory exhausted, or a deadlock) is not a violation.

### How to report

Open a "Soundness hole" issue (its template asks for each item):

- the smallest program you can make that still trips the monitor;
- the output of `weir --version`, and the commit (`git rev-parse HEAD`) if you built from a checkout;
- the output of `weir check file` and of `weir explore file`, which names the monitor and prints the `--coins` path of the violating run;
- `weir run --coins <path> --trace-steps file` for that path, if the trace is short;
- if you have it, the neighbouring program the checker *rejects*, with the rule it names and what `weir run --unchecked` prints for it: that shows which rule should have caught yours.

[docs/debugging.md](docs/debugging.md) shows how the maintainers take a finding apart (`weir check --explain <line>` prints what the checker believed at a line); a report with that analysis is welcome but not required.

### Tools to hunt with

- `weir explore file` runs every `coin()` and scheduler path of a program (`--max-paths`, `--total-fuel` to go further, `--max-fuel` for longer paths); `weir run --unchecked` shows what a rejection protects.
- The random program generator: `just gen <n> <start>` checks `n` generated programs from seed `start` and explores each accepted one under every monitor; failures are minimised into `target/generate-failures/`.
- The program-mutation fuzzer: `just mutate <secs>` edits every accepted program of the corpus and examples with small AST operators and explores each mutant the checker accepts (`WEIR_MUT_SEED` for a fresh seed); findings are minimised into `target/mutate-failures/`. `just mutate-carriers` and `just self-fuzz` put a local or a parameter of a refused case in a struct, an array or a `Buf`, against either checker.
- AFL++ targets ([fuzz/README.md](fuzz/README.md)): `just fuzz <target>` with `full`, `io` or `kernel` (generator choice sequences), their `-accepted` forms, or `weir`/`w` (program text).
- The native differential: `WEIR_NATIVE_N=<n> cargo test --release --test native generated_programs_differential` compiles generated programs and compares each with the interpreter.

The generator and the fuzzers are seeded and cover what their authors thought of; programs written by hand against a rule's text in core.md find what they do not.

### Hall of fame

Everyone who reports a soundness hole that is confirmed is listed here, with the decision that fixed it.

*No one yet.*

## Licence

Weir is dual-licensed under MIT or Apache 2.0 ([LICENSE-MIT](LICENSE-MIT), [LICENSE-APACHE](LICENSE-APACHE)). Unless you state otherwise, any contribution you submit for inclusion is licensed the same way, without additional terms.
