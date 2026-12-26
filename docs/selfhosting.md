# The toolchain written in Weir

`selfhost/` is a second implementation of `weir`, in Weir: the checker, the interpreter, a compiler with its own assembler and linker, the native runtime, the language server and the commands. It compiles itself. The Rust implementation in `src/` is still the one you install, the one that says whether a program is accepted, and the one every part here is compared with.

| | in Weir | in Rust or C |
|---|---|---|
| reading and formatting a program, and elaborating it to Core W, the explicit core language | yes | yes, the reference |
| the checker | yes, compared with the reference and trusted with nothing | yes: only it decides that a program is accepted |
| the interpreter and `weir explore` | yes | yes, the reference |
| native code | an assembler and linker of its own, for x86-64 and A64; LLVM IR for clang; WebAssembly | LLVM IR for clang |
| the runtime a native program is linked with | yes, for Linux on x86-64 and aarch64 (`selfhost/rt/`), with no libc | C (`src/native/rt.c`, `rt_dev.c`), on every platform |
| std | `std/`, one copy that both read | |
| the Lean model, the generators, the fuzzers, the test suites | no | Lean, Rust and Python |

## It makes itself

`just bootstrap` has the self-hosted compiler build `selfhost/weir.weir`, the whole `weir` command, until the result stops changing:

1. the Rust `weir` and clang make `asm1`, the self-hosted compiler alone (`selfhost/asm.weir`);
2. `asm1` makes the runtime and itself again, as `asm2`, and `asm2` makes `weir1`;
3. `weir1` makes `weir2`;
4. `weir2` makes `weir3`.

`weir2` and `weir3` must be the same file, byte for byte. Then `weir2` checks the source it was made from.

From step 2 on there is no C toolchain: the steps run on a copy that holds `std/` and `selfhost/` and no C, and their `PATH` is one directory where `clang`, `cc`, `ld` and the like are stand-ins that write down who called them and fail. The recipe fails if one was called, and if `weir2` needs a dynamic loader.

At cad1f1e00 (2026-12-25, x86-64 Linux, a machine three times overloaded: compare the CPU seconds), `just bootstrap diverse` printed:

```text
std/ and selfhost/ at cad1f1e00: 792 files, 364,416 lines; 32 cores
asm1     by the Rust weir, clang         279.9 s    156.5 CPU-s   2,211 MiB    32,611,096 bytes  b13a47e201d4d971
rt       by asm1                          28.7 s 13 objects, 1,797,912 bytes
asm2     by asm1                          63.5 s     84.0 CPU-s     965 MiB    16,434,616 bytes  c3a1d86458260121
weir1    by asm2                         110.8 s    101.5 CPU-s   4,362 MiB    92,879,544 bytes  0364d487bd306c23
weir2    by weir1                         82.2 s     60.4 CPU-s   4,058 MiB    74,399,184 bytes  702bfea10063f53e
weir3    by weir2                        124.1 s    125.9 CPU-s   4,147 MiB    74,399,184 bytes  702bfea10063f53e
weir2 = weir3, byte for byte; no C toolchain was reached for, and neither needs a loader
llvm1    by the Rust weir, clang        1205.3 s    892.3 CPU-s  11,363 MiB   264,684,416 bytes  6d0793791f07039a
llvm2    by llvm1                        170.3 s    280.3 CPU-s   4,191 MiB    74,399,184 bytes  702bfea10063f53e
weir2 = llvm2: a weir that Rust and LLVM compiled and one that Weir did make the same
check    by weir2                        336.4 s    546.8 CPU-s   4,048 MiB  selfhost/weir.weir: 2 errors
bootstrap: a fixed point, but weir2 refuses the source it is made from; target/bootstrap/weir2
```

So the files are the same, and the last step still fails (exit 3): the self-hosted checker reports two errors in its own source. Both are false. The Rust `weir` checks that source whole when it makes `llvm1`, and accepts it.

| to | run |
|---|---|
| start from a self-hosted `weir` you have, with no Rust and no clang | `just bootstrap from=<weir>` |
| compare two ways to a first `weir` | `just bootstrap diverse` |
| leave out the check of its own source | `just bootstrap unchecked` |
| have each `weir` built by the optimiser that it has | `just bootstrap optimised` |
| have a difference say its line in the source | `just bootstrap lines` |
| see where two programs differ | `just bootstrap diff <a> <b>` |

**What it shows.** That the compiler, made by itself, makes itself again. This finds a miscompile that the compiler's own source meets and that changes what the compiler then writes. It says nothing of code the compiler does not use, and a fault that copies itself faithfully would pass.

**The second way in.** `diverse` answers part of that last doubt, as [diverse double-compiling](https://dwheeler.com/trusting-trust/) does. `weir1` is made by the self-hosted compiler, with its own optimiser and assembler. A second one, `llvm1`, is made by the Rust front end and LLVM alone. The two share no code generator, and what each makes of the source must be the same file. What they share is clang, which compiled `asm1` too.

**When it fails.** The recipe names the first function that differs and shows its instructions in both programs. An address that moved because something before it grew is not counted, so the function named is where the difference begins. It then tells whether one compiler differs from itself from run to run, and looks for the smallest program in `examples/` that the two compile differently.

## The map

A program goes from left to right; each arrow is a value one part hands the next. `Mir` is the mid-level code: functions of plain instructions, one for each use of a generic item. `opt` runs only where it is asked for.

```text
.weir ─ surface ─▶ tree ─ elab ─▶ Core W (ast.weir) ─┬─ check ──▶ diagnostics, interfaces
.w ──── parse ───────────────────▶                   ├─ interp ─▶ outcomes, one or every path
                                                     └─ native ─▶ Mir ─ opt ─▶ Mir ─┬─ x86, arm64 ─▶ program
                                                                                    ├─ emit ─▶ LLVM IR
                                                                                    └─ wasm ─▶ module
rt: linked into each program         tool, lsp: the commands and the editor's server over all of it
```

| directory | what it does | start reading at | lines |
|---|---|---|---:|
| `selfhost/` itself | Core W's lexer, tree, parser and printer; what the parts share; the programs | [selfhost/README.md](../selfhost/README.md) | 14,200 |
| `surface/` | reads a `.weir` file into a lossless tree, and lays one out (`weir fmt`) | `parse.weir`, `layout.weir` | 9,000 |
| `elab/` | surface to Core W, and the errors that are the surface's (`S-…`) | `program.weir` | 51,900 |
| `check/` | the rules of [core.md](core.md) | `program.weir` | 80,800 |
| `interp/` | runs Core W under every monitor, on one path or all | `program.weir`, `explore.weir` | 28,600 |
| `native/` | Core W to the mid-level code `Mir`, and that to LLVM IR | `program.weir`, `mir.weir` | 27,700 |
| `opt/` | makes `Mir` shorter and faster | `program.weir` | 7,500 |
| `machine/` | what is of no machine's instructions: a home for each value, ELF objects, the linker, debug lines, a program from `Mir` | `build.weir`, `program.weir`, `link.weir` | 5,700 |
| `x86/` | `Mir` to x86-64's instructions | `program.weir`, `select.weir` | 6,300 |
| `arm64/` | `Mir` to A64's | `program.weir`, `select.weir` | 5,600 |
| `wasm/` | `Mir` and the runtime to one WebAssembly module | `module.weir` | 6,900 |
| `rt/` | the runtime: heap, regions, scheduler, io_uring and epoll, files, the simulated device | `alone.weir` | 20,900 |
| `tool/` | a function for each command, over what the parts offer | `toolchain.weir`, `whole.weir` | 23,200 |
| `lsp/` | the language server | `server.weir` | 12,400 |

The lines are of `find selfhost/<directory> -name '*.weir' | xargs cat | wc -l`, tests included.

The seams, for changing one part without the others:

- **Core W is the first seam.** `elab` writes the tree of `ast.weir`; `check`, `interp` and `native` each start from it. `weirc --core` prints it as text, `.w` files are that text, and every part after it takes one. `native` knows none of the others. `check` shares `elab`'s table of names (`elab/name.weir`), and `interp` reads declarations and types through `check`'s tables (`check/decl.weir`, `check/types.weir`).
- **`Mir` is the second.** `opt` takes it and gives it back; `x86`, `arm64`, `wasm` and `native/emit.weir` only read it. `native/model.weir` says what a `Mir` program does, so the optimiser and the backends are tested without running a compiler.
- **A machine is data and four effects.** `Registers` and `Format` say which registers hand over what and how ELF numbers its addresses; `Selects` answers the allocator, `Writes` the walk over a function, `Wire` the linker, `Machine` the assembly of a program. `machine/target.weir` names the machines, `machine/build.weir` picks the handlers. In `rt/`, the file that differs is `linux.weir`: another machine's is of the same name in the directory `machine/target.weir` says, and is read in its place.
- **What a part may ask of its caller is an effect**: a file (`Source`), a report (`Report`, `Diagnose`), a form it does not have (`Refuse`), more cores (`Many`). A program picks the handlers, a test picks others.
- **The commands see one effect, `Toolchain`** (`tool/toolchain.weir`), so they are checked and tested without a compiler behind them.
- **What comes out does not depend on how many threads made it** (`many.weir`): work is cut into parts and taken back in the order of the work. `weir2` and `weir3` would differ otherwise.

## How each part is judged

Each part has a suite that holds it to the Rust one. `just selfhost` runs all of them, `just selfhost <suite>…` the ones you name. A landing that changes `selfhost/` or one of these suites runs them: whole, but for `selfhost_run`, `selfhost_native`, `selfhost_tool` and the tests of `selfhost_programs`, which take every twentieth case, another twentieth each landing. `just background` runs all of them whole, on master. A suite pins what agrees, in a constant that only rises or a list that only shrinks, so today's number is in the file named here. A sample only notes a line of such a list that agrees by now; the whole run fails on it.

| part | suite | what must agree | today's number |
|---|---|---|---|
| Core W's reader and printer | `selfhost` | the text `weir elaborate` prints, over every corpus file; the errors | `selfhost/roundtrip.known`, the files that differ |
| surface reader, `weir fmt` | `selfhost_fmt` | tokens, tree, errors and layout of every tracked `.weir` file | none may differ |
| elaborator | `selfhost_elab` | the Core W of `selfhost/`, `examples/` and the surface accept cases | none may differ |
| checker | `selfhost_check` | the rule and line of each fault of the reject cases; nothing told of an accept case; the same of small mutants of the accept cases | `tests/selfhost_check/known`, what the two say apart; `EXTRA`, those with a reason, and `MUTANTS` in tests/selfhost_check.rs |
| interpreter | `selfhost_run` | what `weir run` and `weir explore` print, on every path of every corpus case | `selfhost/run.known`, the cases that differ |
| native backend, LLVM | `selfhost_native` | output, exit status and allocations of each program compiled | `COMPILED` and `COMPILED_WHOLE` in tests/selfhost_native.rs |
| x86-64 backend, linker | `selfhost_x86` | the same without LLVM; the bytes of each instruction are `llvm-mc`'s | `COMPILED` in tests/selfhost_x86.rs |
| A64 backend | none: by hand, under qemu-user | the words of each instruction are `llvm-mc`'s (`selfhost/encodings_arm64.weir`); random `Mir` programs against the model (`selfhost/drawn_arm64.weir`); the accept cases as `weir run` has them | 2,486 of 2,492 Core W programs and 1,122 of 1,124 surface ones that this toolchain compiles; the others call functions that only C's library has |
| runtime | `selfhost_rt` | programs that reach every part of it, linked with no C, do as `weir run` | none may differ |
| commands, language server | `selfhost_tool` | stdout, stderr and status of each command line in tests/selfhost_tool.d/; each recorded editor session | `known` there and in tests/lsp-sessions/ |
| the modules themselves | `selfhost_programs` | each checks clean under the Rust `weir`, its interface is current, its tests pass | none may differ |
| WebAssembly backend | `just playground-self-smoke` | what the command line prints, over the playground's programs | printed |
| all of it | `just bootstrap` | itself | printed |

These print the numbers pinned at your commit:

```sh
grep -E 'const COMPILED' tests/selfhost_*.rs
grep -vc '^#' selfhost/*.known tests/selfhost_check/known tests/selfhost_tool.d/known tests/lsp-sessions/known
```

At cad1f1e00 (2026-12-25): `PAIRS` 3,432, `COMPILED` 2,770 and `COMPILED_WHOLE` 1,979, 41 for the x86-64 suite, and 176 corpus files in `selfhost/run.known`, of 7,324.

## Working on it

Read [idioms.md](idioms.md) and two modules of the part first. The Rust `weir` judges what you write; the self-hosted one compiles it.

```sh
cargo build --release                                      # the Rust weir, once
alias weir=$PWD/target/release/weir

weir check --lib selfhost/check/loan.weir                  # the module you edit, in seconds
weir fmt --write selfhost/check/loan.weir
weir interface --bless --lib selfhost/check/loan.weir      # after a change to a `pub` item
weir test --native selfhost/diff_test.weir                 # one module's tests

just selfhost-build selfhost/check.weir /tmp/check         # a program, by the assembler, in seconds
weir elaborate p.weir > p.w && /tmp/check p.w              # what it says of one program

just selfhost selfhost_check                               # the part against the Rust one
just bootstrap                                             # after a change to elab, native, opt, x86, rt or std
```

- **Every module with a `pub` item has an `.iface`** beside it, which its callers are checked against. `weir check` fails while it is stale, `--bless` rewrites it, and its diff is part of the change.
- **Each part is a program too.** `selfhost/check.weir`, `run.weir`, `vet.weir`, `compile.weir` and the others in [selfhost/README.md](../selfhost/README.md) take one file and print one thing. They build faster than the whole `weir`, and `--check` on `asm` and `weirc` also checks the mid-level code on the way.
- **A difference from the Rust one is a question.** docs/core.md, docs/surface.md and docs/commands.md say which of the two is right. The Rust one has been wrong.
- **`weir build --unchecked`** exists only in the self-hosted `weir`, and its `--help` leaves it out. It builds a program without judging it, which the bootstrap does to judge its source once and not at each step.

## What it cannot do yet

- **Say that a program is accepted.** Its checker misses faults that `weir check` finds, and now and then reports one that is not there, in its own source too. `just selfhost selfhost_check` counts both.
- **Make native code without clang for anything but Linux on x86-64 and aarch64.** `weir build --target aarch64-linux` makes a static program from either; what it was made on is the default. aarch64 is judged under qemu-user, not on a machine.
- **`weir build -O3`, `-Os`, `-Oz`, a CPU's features, `--remarks`, `--tsan` or `--link-lib` without clang.** They go through LLVM. `-O1`, `-O2` and `-O` are the self-hosted optimiser's (`selfhost/opt/`), which needs no clang. What `-O3` still gives, on `wgrep` counting a pattern over this tree: 109 M instructions and 78 ms, where `-O` takes 384 M and 124 ms and no `-O` 935 M and 252 ms. What it costs: clang 23.1 or newer, and 24 s of CPU for the build where `-O` takes 5. Others lose less: `weir fmt` of one module runs 63 M instructions at `-O`, 55 M at clang's `-O2`.
- **Everything `weir` can.** `weir explore --conform`, `weir query residual` and a few forms are refused by name (`not in this toolchain yet`) and not answered. The lines that differ are in tests/selfhost_tool.d/known.
- **Install itself.** `selfhost/pack.weir` puts the program and the files it reads into one file, but no recipe installs it: use the Rust `weir`.
