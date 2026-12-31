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
| the generators and the fuzzers | `selfhost/fuzz.weir`: edits of the corpora, programs by productions, neutral rewrites | yes, Rust and Python |
| the Lean model, the test suites | no | Lean, Rust and Python |

## It makes itself

`just bootstrap` has the self-hosted compiler build `selfhost/weir.weir`, the whole `weir` command, until the result stops changing:

1. the last `weir` it made (`target/selfhost/weir`, where you may put a release's) makes `weir1`;
2. `weir1` makes `weir2`;
3. `weir2` makes `weir3`, on fewer cpus than `weir2` was made on, and checks the source it was made from.

`weir2` and `weir3` must be the same file, byte for byte. With std, the runtime and the documents put after it (`weir pack`), it is the next `target/selfhost/weir`: one file that needs nothing beside it. `just install-self` copies it to `~/.local/bin`, or to the directory you name.

With no earlier `weir`, with one too old for the source (a built-in function changed since), or with `just bootstrap rust`, step 1 is longer: the Rust `weir` and clang make `asm1`, the self-hosted compiler alone (`selfhost/asm.weir`); `asm1` makes the runtime and itself again, as `asm2`; and `asm2` makes `weir1`.

After what the Rust `weir` makes there is no C toolchain: the steps run on a copy that holds `std/` and `selfhost/` and no C, and their `PATH` is one directory where `clang`, `cc`, `ld` and the like are stand-ins that write down who called them and fail. The steps say `WEIR_BACKEND=own` ([below](#the-speed-of-what-it-builds)), so none is called. The recipe fails if one was called, and if `weir2` needs a dynamic loader.

At f2bd5372d (2026-12-25, x86-64 Linux, 32 threads under a load of 60 to 100), `just bootstrap` printed:

```text
weir1    by weir                          45.9 s    118.9 CPU-s   6,067 MiB   109,059,600 bytes  c61e22d232c18d32
weir2    by weir1                         48.5 s    119.8 CPU-s   6,097 MiB   109,059,600 bytes  67a15ec3e1109bb6
weir3    by weir2                         47.4 s    119.7 CPU-s   6,086 MiB   109,059,600 bytes  67a15ec3e1109bb6
check    by weir2                         68.4 s    138.3 CPU-s   3,257 MiB  selfhost/weir.weir: no errors
weir2 = weir3, byte for byte; no C toolchain was reached for, and neither needs a loader
bootstrap: ok, in 170 s; target/selfhost/weir
```

`weir1` differs there because the compiler had just been mended: the one before it wrote other code. At cad1f1e00, a few hours earlier and without `-O`, `just bootstrap diverse` printed:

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

The two errors were false: the Rust `weir` checks that source whole when it makes `llvm1`, and accepts it. A `weir2` that refuses its own source fails the bootstrap with exit 3.

| to | run |
|---|---|
| start from another self-hosted `weir`, and fail where it is too old | `just bootstrap from=<weir>` |
| start from the Rust one and clang | `just bootstrap rust` |
| compare two ways to a first `weir` | `just bootstrap diverse` |
| leave out the check of its own source | `just bootstrap unchecked` |
| keep the optimiser out of it | `just bootstrap plain` |
| have a difference say its line in the source | `just bootstrap lines` |
| see where two programs differ | `just bootstrap diff <a> <b>` |

**What it shows.** That the compiler, made by itself, makes itself again. This finds a miscompile that the compiler's own source meets and that changes what the compiler then writes. It says nothing of code the compiler does not use, and a fault that copies itself faithfully would pass.

**The second way in.** `diverse` answers part of that last doubt, as [diverse double-compiling](https://dwheeler.com/trusting-trust/) does. `weir1` is made by the self-hosted compiler, with its own optimiser and assembler. A second one, `llvm1`, is made by the Rust front end and LLVM alone. The two share no code generator, and what each makes of the source must be the same file. What they share is clang, which compiled `asm1` too.

**When it fails.** The recipe names the first function that differs and shows its instructions in both programs. An address that moved because something before it grew is not counted, so the function named is where the difference begins. It then tells whether one compiler differs from itself from run to run, and looks for the smallest program in `examples/` that the two compile differently.

## Starting with no Rust

A tree without Rust begins from a release. All it takes is an earlier self-hosted `weir`, for x86-64 or aarch64 Linux, and a POSIX shell:

```sh
tar xzf weir-0.1.0-x86_64-linux.tar.gz
scripts/seed.sh weir-0.1.0-x86_64-linux/weir     # in the source tree; writes target/seed/weir
```

`scripts/seed.sh` runs the same three steps and the check, with no Python, no `just`, no C compiler and no C library. What it writes depends on the source and the commit it is told (`WEIR_COMMIT`), and not on the `weir` it began with, nor on any clang: it builds with `WEIR_BACKEND=own` ([below](#the-speed-of-what-it-builds)), as the bootstrap does.

`just release-self` (`scripts/release.sh`) makes a release that way: from this commit, a `weir` for each of the two machines, each in a `.tar.gz` with the licences, and `SHA256SUMS` of the archives and of the programs. The aarch64 one is made on the same machine. Made twice, from two different earlier `weir`s, the files are the same.

Run once from nothing, at 1d3060ebc: in an Alpine container with no network, no compiler and no libc but musl, holding the x86-64 archive and the source, `scripts/seed.sh` took 150 s with its check, and its `weir` was the release's own, byte for byte. At 89a592a8b, releases made from two different earlier `weir`s had the same four checksums, and the aarch64 `weir`, under qemu-user, checked a program and built it for both machines.

The first self-hosted `weir` came from the Rust one, so today's trust goes back to it. `just bootstrap rust` walks that way again.

### What a commit may ask of the weir before it

From the day the Rust `weir` is frozen, the self-hosted `weir` of each commit of master makes the next one, with no other compiler. Until then the Rust one bridges a change that the last `weir` cannot follow, and a commit owes nothing.

What a `weir` cannot follow is a change of what is built into it: a built-in function's signature, a new one, a form of the language. It reads std's declarations of the built-ins (`#[builtin]`), and refuses one it does not know. So such a change lands in two commits, each made by the `weir` of the one before:

1. The compiler learns the new form and keeps the old. Its own source uses neither the new form nor an item of std that needs it, and std is as it was.
2. Std and `selfhost/` use the new form, and the compiler forgets the old one.

A change of std alone needs no second commit: the last `weir` builds the source with the std it carries, or with the tree's where the source asks for something newer.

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
| `machine/` | what is of no machine's instructions: a home for each value, ELF objects, the linker, debug lines, a program from `Mir` | `build.weir`, `program.weir`, `link.weir` | 7,600 |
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
- **What comes out does not depend on how many threads made it** (`many.weir`): work is cut into parts and taken back in the order of the work, and a function's code is made of that function and what it calls, never of what its thread met before. Lowering starts each function afresh (`Cx::enter`), an instance left halfway to another thread among them. What a thread keeps from one function to the next is room, or answers that are the same whoever asks and in whatever order (`native/replica.weir`). Three things hold it: `weir2` and `weir3` are made on different numbers of cpus, tests/selfhost_tool.rs compares objects made on 1, 3 and 8 threads for both machines, and tests/cases/native/drops_of_a_crowd.case runs a program with functions enough to be cut among them.

## A check again

`weir check`, `build`, `run` and `test` keep what a check read and said, and what each module of an accepted program shows to the others (`tool/verdict.weir`; F-Verdicts in [state-machines.md](state-machines.md)).

- **What it read is as at one of the last 64 checks**: what that one said is said again. An edit undone is answered so. For `selfhost/weir.weir` that is 0.13 G instructions, where a whole check takes 298.
- **Texts have changed**: a part of the program is judged. That is the whole program, in which the modules that the change may matter to are judged now and every other function, private or not, is as it was found to be in the accepted check that differs least. That is 16 to 18 G for most private edits, 11 of them to read the declarations of 780 files, and 15 where the edit is refused.
- **Anything else**, or something wrong outside the edited modules: the whole program is judged.

Of a body, another module's check may read no more than this (`tool/edited.weir`):

1. what is published of it: a `pub` function's entry, a handler's, a `drop`'s, as it was found to be and not as the `.iface` says, which may say more;
2. all of it, where it is a `pub` handler's clause or a trait's provided method;
3. all of it, where it is a private function's, handler's or `const`'s that one of these names, or a type, or another that is read so;
4. the value of a `const` that runs it;
5. whether a clause of it may never end;
6. which items of std it names;
7. what its judgement told that of its callers past the lines of its entry: which of its parameters come to hold a borrow of which, what its tasks hold, what it needs. All of it is one type, `Shown` in `check/shown.weir`. Each of its types says itself by `Tells` and is read back by `Hears` (`check/told.weir`): a field with none does not compile.

**A part leaves nothing out.** Those seven say which modules to judge, not what the others are known by. Each function that is not judged, a private one or a copy made for a row too, and each `drop`, is a unit like any other:

- its acts are what it was found to do: the ops it performs, what it lends an op, what it runs as cleanup (`check/heads.weir`);
- all of its `Shown` is put in the tables where the judgement of its body would have put it, so who reads one of these does not know the two apart;
- the clauses and the `finally` of a handler are judged by their bodies, over functions that are known so. What they are at fault for is told, for it hangs on who installs them. An `impl` is used by its trait alone, which its own module holds it to, and has the lines of its entry;
- one of which nothing is kept is judged with its module, or, where it is std's, the whole program is. Nothing is ever taken for doing nothing.

Nothing of it stands by an `.iface`. `weir check --lib` alone has the other modules' code by their entries, which name the ops that may abort and no other: of any capability that one takes besides, some op is taken to be performed.

**How that is held.** After each whole check, `WEIR_CHECK_CACHE=verify` judges the program again with every unit remembered: with none of its modules judged but the entry, and, of a program of up to 8, with each in its turn; of a refused one those at fault are judged with them. It halts unless the faults are the whole's, unless what the judged modules publish is, and unless each remembered unit is told again as it was told (`recalled` in `tool/verdict.weir`, `retold` in `check/entries.weir`). A table of the checker's that remembered units are not put in fails there.

The kinds of line that an entry has are the variants of `Line` in `check/lines.weir`. Who files a function's and who files a handler's (`check/entry.weir`, `check/installs.weir`) answers each, so a new one does not compile until both do. Nearly every line says what may go wrong at a call, so the more lines the more is refused. These allow something instead, and are worked out from the body each time it is judged: `clauses resume admitting …` and `finally resumes admitting {S}`, `destroyers of T hold only …`, and in a header a declared limit, envelope, `terminal` or `portable`, and what a `const` is known to be. Functions of several modules that call each other in a circle are judged together, from nothing, when the code of one changes.

So an edit of a private body is judged with its own module, unless 3 or 4 reach it. A signature, a type or an import matters to those that use the file.

`WEIR_CHECK_CACHE=0` keeps and reads nothing. `WEIR_CHECK_CACHE=verify` also judges the whole program beside each reuse and halts where they differ. A change to `check/` or `elab/` that makes one unit's judgement ask something new of another has to put that in `Shown`, with where it is read from (`Follow::shown`); one that asks something new of a module's text has to come with it in `tool/exposed.weir` or `tool/edited.weir`.

## How each part is judged

Each part has a suite that holds it to the Rust one. `just selfhost` runs all of them, `just selfhost <suite>…` the ones you name. A landing that changes `selfhost/` or one of these suites runs them: whole, but for `selfhost_run`, `selfhost_native`, `selfhost_tool` and the tests of `selfhost_programs`, which take every twentieth case, another twentieth each landing. `just background` runs all of them whole, on master. A suite pins what agrees, in a constant that only rises or a list that only shrinks, so today's number is in the file named here. A sample only notes a line of such a list that agrees by now; the whole run fails on it.

| part | suite | what must agree | today's number |
|---|---|---|---|
| Core W's reader and printer | `selfhost` | the text `weir elaborate` prints, over every corpus file; the errors | `selfhost/roundtrip.known`, the files that differ |
| surface reader, `weir fmt` | `selfhost_fmt` | tokens, tree, errors and layout of every tracked `.weir` file | none may differ |
| elaborator | `selfhost_elab` | the Core W of `selfhost/`, `examples/` and the surface accept cases | none may differ |
| checker | `selfhost_check` | the rule and line of each fault of the reject cases; nothing told of an accept case; the same of small mutants of the accept cases | `tests/selfhost_check/known`, what the two say apart |
| interpreter | `selfhost_run` | what `weir run` and `weir explore` print, on every path of every corpus case | `selfhost/run.known`, the cases that differ |
| native backend, x86-64, optimiser, runtime | `gate --only native` (selfhost/gate.weir) | each accept program at `-O0` and `-O`, on threads, on the interpreter's own paths: output, exit, allocations, leaks | 5,110 checks, 41 skipped, none may fail |
| built programs on real devices, under signals, limits and C | `gate --only cases native/` | what each file of tests/cases/native says | none may fail |
| native backend, LLVM | `selfhost_native` | output, exit status and allocations of each program compiled | none of Core W's may be refused; `COMPILED_WHOLE` in tests/selfhost_native.rs |
| x86-64 backend, linker | `selfhost_x86` | the same without LLVM; the bytes of each instruction are `llvm-mc`'s | `COMPILED` in tests/selfhost_x86.rs |
| WebAssembly backend | `selfhost_wasm` | the page's engine, made of the whole front end, checker and interpreter at `-Os`, answers what `weir` prints of every sixtieth of the page's programs | none may differ |
| A64 backend | CI's `arm64`, on an aarch64 machine | the words of each instruction are `llvm-mc`'s (`selfhost/encodings_arm64.weir`); random `Mir` programs against the model (`selfhost/drawn_arm64.weir`); the accept cases as `weir run` has them | 2,486 of 2,492 Core W programs and 1,122 of 1,124 surface ones that this toolchain compiles; the others call functions that only C's library has |
| runtime | `selfhost_rt` | programs that reach every part of it, linked with no C, do as `weir run` | none may differ |
| commands, language server | `selfhost_tool` | stdout, stderr and status of each command line in tests/selfhost_tool.d/; each recorded editor session | `known` there and in tests/lsp-sessions/ |
| the modules themselves | `selfhost_programs` | each checks clean under the Rust `weir`, its interface is current, its tests pass | none may differ |
| WebAssembly backend | `just playground-smoke` | what `weir` prints, over the playground's programs | none may differ |
| all of it | `just bootstrap` | itself | printed |

These print the numbers pinned at your commit:

```sh
grep -E 'const COMPILED' tests/selfhost_*.rs
grep -vc '^#' selfhost/*.known tests/selfhost_check/known tests/selfhost_tool.d/known tests/lsp-sessions/known
```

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
- **The checker's quickest loop**: `weir build --unchecked -O selfhost/check.weir` by a self-hosted `weir` takes 12 s, and the program judges a `.w` file in milliseconds. A type error in it is then miscompiled, not told: `weir check selfhost/check.weir` comes first.
- **`gate --only std` judges std by the checker the gate was built with**: build the gate again after a change to `selfhost/check/`.
- **A halt of `selfhost/fuzz.weir` names its own handler**, not the program: `--loud`, then `--show <n>` with the last step's sixteen numbers, tells which.
- **`weir build --whole`, `--parts` and `--parts-copy`** exist only in the self-hosted `weir` ([below](#the-speed-of-what-it-builds)); the Rust one refuses them and says whose they are.
- **`weir build --unchecked` and `weir pack`** exist only in the self-hosted `weir` too, and its `--help` leaves them out. The one builds a program without judging it, which the bootstrap does to judge its source once and not at each step. The other puts what a `weir` reads into the program: std, the runtime's objects for each machine, the C runtime for the flags that need clang, and the documents of `weir explain` and `weir doc`.
- **Where a `weir` reads std from**: `$WEIR_ROOT`, else out of itself where it was packed, else the tree it lies in. Working on `std/` or `selfhost/rt/`, set `WEIR_ROOT` to your tree.
- **`just by=self quick`**, `rebless` and `lint` (or `WEIR_BY=self` in your shell) do what those recipes do with `target/selfhost/weir`, and with no cargo and no clang. They name at the end what still needs the Rust crate and is not done. `quick` builds the tree's own gate and `weir`, whose command lines the gate runs. A case known to fail is a line of tests/cases/self.known, whichever part it is of: the gate fails on a failure that is not there and on a line that passes, and `target/by-self/gate --all` tells them all.

## What `weir build` makes

A program that calls no function of C's is linked with nothing but the runtime in `selfhost/rt/`: a static file that asks for no loader. One that calls some, or names a library (`--link-lib`), is linked with C's library, which then starts it, and whose heap and threads the runtime uses. Both lie wherever the system puts them (PIE), and what holds an address is read-only once it runs. A library is a shared one or an archive, looked for where distributions keep theirs and where `LIBRARY_PATH` says. The linker takes C's and C++'s objects: archives, sections that are there once, thread storage, constructors, exceptions, functions that pick their code as the program starts (IFUNC). What a C compiler's code calls of its own compiler it takes from the newest `libgcc.a` under `/usr/lib/gcc`.

| flag | what it does here |
|---|---|
| none, `-O0` | the instructions as lowered, each function's calls resolved in place: the fastest to build |
| `-O1`, `-O2`, `-O`, `-O3`, `-Os`, `-Oz` | LLVM's clang at its level of that name, with the flags the Rust `weir build` gives it ([below](#the-speed-of-what-it-builds)). The linker here links what clang compiles, with the runtime above. What nothing reaches is left out, and functions and constants that are alike are there once |
| the same, with no clang | the optimiser in `selfhost/opt/`, and a line that says so. `-O1` is `-O`. `-O3` takes in functions up to three times as large: 5 to 12% fewer instructions on some programs, up to 35% more on one, 8% larger. `-Os` and `-Oz` are the same as each other: only what is no longer than its call is taken in, and no function is aligned |
| `-Os`, `-Oz` | the runtime too is made small, by the backend here |
| `--target-cpu`, `--target-feature` | clang's names. What the program takes for granted is the whole set of `Sse42`, `Avx2`, `Bmi2` or `Avx512` (`Cpu` answers `true` without asking), or nothing: a part of a set is of use to clang alone. The runtime is made for the baseline |
| `--target` | `x86_64-linux` or `aarch64-linux`, at each level as above: clang compiles for the other machine, and the runtime and the linker here need no C library of its |

## The speed of what it builds

**Weir does not compromise on the speed of compiled programs.** This toolchain does not replace the Rust one while its optimised builds make slower programs than `weir build -O` does through LLVM and clang.

- **An optimised build is LLVM's**: above `-O0`, `weir build` writes LLVM IR and has clang 23.1 or newer compile it, `WEIR_CLANG` or the `clang` on `PATH`. The backend here takes its place once it measures equal.
- **The backend here is for quick builds without optimisation, and for machines without clang.** There an optimised build works too, and says that its program may be slower:

```text
note: this toolchain's own backend optimised the program, which may be slower than LLVM's: `clang` not found in PATH: No such file or directory (os error 2); install clang 23.1 or newer, or set WEIR_CLANG to one
```

- **`WEIR_BACKEND=own` asks for the backend here by name**, and nothing is said. What must not depend on whether there is a clang sets it: the bootstrap, `scripts/seed.sh`, `just release-self`, `just by=self`, the page's engine. An earlier `weir` that does not know the variable has no other backend. `--remarks` and `--tsan` are LLVM's whatever it says.
- **The runtime is the one in `selfhost/rt/` either way**, so a program starts, halts, reports and links alike at every level, needs no C library's headers, and can be made for the other machine. It costs no speed: over the programs below the same objects took at most 3% more instructions with it than with the C runtime, and down to a fifth where a program does little but free, wait or start.

On 27 December 2026, x86-64, over 71 programs of `bench/` at `-O`, against the Rust `weir build -O`, both run by turns and the least of nine runs taken:

| program | instructions | cycles | why |
|---|---:|---:|---|
| 43 programs | 0.86 to 1.14 | 0.95 to 1.05 | |
| 23 programs | 0.07 to 1.02 | 0.13 to 0.94 | the runtime starts, frees and wakes in fewer steps; tasks that yield deep and decoders have shorter code |
| `lines` `before`, `find` | 1.05, 1.01 | 1.08, 1.05 | LLVM lays out the same search loop otherwise, from IR of another shape |
| `regex` `url` | 1.04 | 1.08 | the same, in the loops that step the automaton |
| `serde` `canada` `json-encode` | 1.01 | 1.08 | four tenths of the difference is the runtime's `memcpy` beside glibc's; the rest as above |
| `tree_fast` `1` | 1.04 | 1.28 | a run of 0.3 ms; with sixteen times the keys it takes 0.88 of the cycles |

Without clang the programs of the backend here took 1.15 times the instructions and 1.16 times the cycles of LLVM's in the mean; `utf8` took 2.6 times as many.

**A large program is compiled in parts**, a clang each, since LLVM works on one at a time (`selfhost/native/parts.weir`). How it is cut is yours to set:

| flag, above `-O0` | what it does |
|---|---|
| none | parts by the program's size, one for each 45,000 instructions of `Mir`, some 2 MB of IR; a program under 225,000 is one |
| `--parts <n>` | at most n parts, whatever the size. No function is cut, so a program has no more parts than functions |
| `--whole` | one part: `--parts 1` |
| `--parts-copy <percent>` | how large the copies are that a part gets of other parts' functions, to inline them, against its own size: 150 where nobody says, none with 0 |

**Leave the flags out while you develop, `--parts-copy 0` where the build is what you wait for, and ship with `--whole`.** `-O0`, `--tsan` and `--emit-llvm` have one piece whatever is asked, so the flags are refused beside them (exit 2), as `--parts-copy` is where one part is asked for. With `WEIR_BACKEND=own`, or where there is no clang, the backend here makes one piece too, and a line says so. `weir test --native` optimises nothing and takes none of them.

A count below what the size asks for is no quicker way to `--whole`: `weir` in 16 parts took more CPU time than in one, and more memory than any other setting.

- **How it is cut is of the program alone**, not of the machine, and the objects are linked in the order of the parts; the processors and the memory there are say only how many clangs run at once. Those are the ones `weir` may use, by its affinity mask and its control groups.
- **The program is the same, byte for byte, on any number of processors**, at each setting and with `-g`. Another setting makes another program, whose `--manifest` says how it was cut; no object is kept from one build to the next.
- **A part holds functions that call each other**, those with the fewest callers put with them first. For LLVM to inline as it would in the whole, a part has copies of the small and the `#[inline]` functions that it calls in others, the nearest first, until they are as large as `--parts-copy` allows.
- **A program under 225,000 instructions stays whole**, all of `bench/` among them. Cut in two or more, `serde` `twitter` took 4 to 6% more instructions and two patterns of `regex` 3% more, to save three seconds.
- **Larger ones are as fast or up to 6% slower** than what one clang makes: LLVM learns less of a function whose callers it does not all see. The table has what was measured.
- **Any linker links them**: the one here, `ld` and `lld` make programs that do the same.
- **`-g`, `--remarks`, `--confine` and `--target` are of the parts too.** `--remarks` then tells of the parts, a loop once for each way LLVM left it. `--tsan`, `--emit-llvm` and `weir test --native`, which is not optimised, have the program whole.
- **When clang fails on a part, the build says which** and ends with exit 7; a clang the kernel ended for want of memory is told by its signal. One that cannot start because the host has no room for another process waits for one of the others to end.
- **SIGHUP, SIGINT, SIGQUIT and SIGTERM end every clang**, one behind a script that waits for it too, and nothing is left in `$TMPDIR`. Each clang leads a process group of its own, so a terminal's Ctrl-C reaches `weir` alone, which ends them. A signal that `weir` was started to ignore, as under `nohup`, ends nothing.
- **A release of `weir` is not made in parts**: `scripts/release.sh` and `scripts/seed.sh` use the backend here, and no clang.

On 28 and 29 December 2026, at `-O` on four hardware threads of a host that other work kept busy (a load of 55 to 95 on 32 threads), so that the wall times are long and tell only which setting is quicker. The builds of `wgrep` and `selfhost/compile.weir` are the least of three, those of `weir` one each. Memory is that of all processes at once. The last column is the cycles of the program made over those of the one by `--whole`, run just before it: the median of 21 to 25 pairs, for `wgrep`'s three searches, for `compile` compiling `wgrep`, and for `weir` building, formatting and checking.

| program | setting | parts | wall | CPU | memory | binary | cycles |
|---|---|---:|---:|---:|---:|---:|---:|
| `wgrep` | `--whole` | 1 | 14.2 s | 13.1 s | 365 MiB | 1.51 MB | 1 |
| | none | 6 | 7.1 s | 19.2 s | 607 MiB | 1.57 MB | 1.02, 1.00, 1.00 |
| | `--parts 4` | 4 | 7.7 s | 19.9 s | 658 MiB | 1.57 MB | 0.98, 1.00, 1.00 |
| | `--parts 16` | 16 | 7.5 s | 19.4 s | 563 MiB | 1.56 MB | 1.04, 1.00, 1.02 |
| | `--parts 64` | 64 | 7.7 s | 19.1 s | 514 MiB | 1.57 MB | 1.02, 1.00, 1.03 |
| | `--parts-copy 0` | 6 | 6.4 s | 17.3 s | 595 MiB | 1.54 MB | 1.59, 1.38, 1.54 |
| `compile` | `--whole` | 1 | 72 s | 61 s | 931 MiB | 2.91 MB | 1 |
| | none | 19 | 34 s | 101 s | 1,141 MiB | 3.36 MB | 1.02 |
| | `--parts 4` | 4 | 29 s | 80 s | 1,412 MiB | 3.28 MB | 1.04 |
| | `--parts 16` | 16 | 41 s | 87 s | 1,165 MiB | 3.35 MB | 1.08 |
| | `--parts 64` | 64 | 40 s | 103 s | 1,020 MiB | 3.34 MB | 1.09 |
| | `--parts-copy 0` | 19 | 31 s | 41 s | 1,234 MiB | 2.62 MB | 1.62 |
| `weir` | `--whole` | 1 | 177 min | 79 min | 8,132 MiB | 60.7 MB | 1 |
| | none | 248 | 20 min | 39 min | 5,018 MiB | 50.4 MB | 1.03, 1.03, 1.06 |
| | `--parts 16` | 16 | 60 min | 106 min | 9,766 MiB | 67.5 MB | 1.02, 1.03, 1.03 |
| | `--parts 64` | 64 | 44 min | 81 min | 6,906 MiB | 66.3 MB | 1.04, 1.04, 1.05 |
| | `--parts-copy 0` | 248 | 5 min | 10 min | 4,296 MiB | 32.8 MB | 1.62, 1.87, 2.10 |

Twice the copies, `--parts-copy 300`, made no program faster by more than its runs differ, and took 118 minutes of CPU time for `weir`.

With little else on the host, a day before: `wgrep` took 5.0 s in parts, 11.3 s in one and 9.2 s by the Rust `weir` with its cache empty; `weir` took 5.3 minutes in parts on twelve hardware threads and 38.7 in one. The backend here takes 0.6 s for `wgrep`. `compile` in parts took 0.81 of the cycles of the one that the Rust `weir build -O` makes.

## What still asks for Rust

`just by=self <recipe>`, or `WEIR_BY=self` in your shell, has a recipe use `target/selfhost/weir`. This is what then remains, and what each waits for:

| what | who runs it | what it is for, and what takes its place |
|---|---|---|
| `cargo test` over the cases | `just quick`, `check`, `handoff`, `land`, `background`, CI | whether every case has the verdict its header states. `selfhost/gate.weir` judges the same cases but for those of tests/cases/self.known; `just by=self quick` runs it, the other recipes do not yet |
| the generators and mutators of programs | `just gen`, `mutate`, `mutate-set`, `model-gen-diff`, `model-frag-diff`, `fuzz`, `fuzz-smoke` | programs nobody wrote. `just self-fuzz` runs the carriers of `selfhost/fuzz.weir` and no recipe its other modes yet; AFL's search by coverage has nothing in its place |
| mutants of `src/` | `just mutants`, `mutants-diff`, `mutants-owed`, `weir-mutants` | which line of the Rust checker no case holds. `just self-mutants` asks that of the self-hosted one |
| clippy, `just stable`, `just coverage`, `just metrics --compile`, `tests/selfhost*.rs` | `just lint`, `check`, `selfhost`, `land`, CI | the Rust crate itself, and the self-hosted parts against it: they go where it goes |
| `src/stdlib/checked.txt`, docs/corpus.md, docs/rule-examples.md, the goldens of tests/cli | `just rebless` | files written by the Rust checker or its suites |
| the tables of std::bytes for reading floats | `cargo test --test floats` | powers of five, and cases from Rust's `str::parse` |
| clang | `weir bind`; `weir build -O` and the levels beside it, `--remarks`, `--tsan`; `just bootstrap rust`, `diverse` | C's headers read as C reads them, the speed of optimised programs until the backend here is as fast ([above](#the-speed-of-what-it-builds)), LLVM's remarks, a race detector, and the first `weir` where there is none |
| macOS and Windows | the release, CI | the self-hosted compiler makes programs for Linux alone |

With no Rust and no clang: `just bootstrap`, `install-self`, `release-self`, `unicode`, `matrices`, `matrices-diff` and `scripts/seed.sh`; with Lean too, `model`, `model-diff`, `model-matrices-diff` and `certify`.

## What it cannot do yet

- **Undo what an older one compiled.** From commit b8ac35ad6 until landing 26 `weir build -O` and `-Os` of the self-hosted `weir` could give a wrong answer: for a chain of comparisons, for a loop entered in its middle, and for short loops of a task that yields in them, 14 in 1,000 functions drawn for that shape. Programs built so are to be built again; without `-O`, and by the Rust `weir`, they are right. Two more, until master 5209bf9f71: at any level, a `match` or a switch over more than 64 values where one arm lists several of the first 64 could take the wrong arm; and with `-O` or `-Os` from 25 December 2026, a loop that adds 1 to a variable and on one way sets it to itself could count wrong, and for aarch64 a count of the lanes for which a comparison holds was wrong for lanes wider than a byte. And from 25 December 2026, at any level and with clang too, a `drop` block that performs could reach the wrong handler: the outer of two of its effect, or, where the types it drops lead back to themselves, another effect's.
- **Say that a program is accepted.** Its checker misses faults that `weir check` finds, and now and then reports one that is not there. `just selfhost selfhost_check` holds both to `tests/selfhost_check/known`.
- **Make native code without clang for anything but Linux on x86-64 and aarch64.** `weir build --target aarch64-linux` makes a static program from either; what it was made on is the default. aarch64 runs on every push on an aarch64 machine (`scripts/arm64.py`, CI's `arm64`): 5,740 programs, each threaded one a hundred times, and the compiler making itself there to the same bytes.
- **`weir build --remarks` or `--tsan` without clang.** `--remarks` prints what LLVM did, so it has nothing to say of another optimiser. `--tsan` needs a runtime that keeps each thread's clock and what last touched each word. Every other flag works without clang ("What `weir build` makes", above), an optimised build with a line that says it may be slower.
- **Hand clang what the checker proved.** The Rust `weir` tells LLVM the range of an integer parameter and of a result; the IR here says which parameters nothing else reaches, and no ranges. Over the programs above the ranges change nothing.
- **Name a program's functions where clang compiled it.** A profile of a `weir build -O` program shows `weir.f33` and not `lemire`; `-g` gives each instruction its line, and without `-O`, or with `WEIR_BACKEND=own`, the names are there.
- **Everything `weir` can.** `weir explore --conform`, `weir query residual` and a few forms are refused by name (`not in this toolchain yet`) and not answered. The lines that differ are in tests/selfhost_tool.d/known.
- **Run on macOS.** A program is made for Linux; the Rust `weir` is the one for a Mac.
