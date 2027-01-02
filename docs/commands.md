# Commands

The first half is for people using `weir`: one section per command. The second half, "For maintainers", is for people working on this repository.

## Using weir

Install: README.md "Install" (rustup, then `cargo install --path .`; LLVM clang 23.1 or newer for `weir build` on Linux or macOS 13+ on Intel or Apple Silicon).

```sh
weir check file.weir              # check: `ok` or diagnostics
weir run file.weir -- a b         # check, then interpret
weir test file.weir               # run each `#[test]` function and doc test
weir explore file.weir            # every coin and scheduler path
weir build -O file.weir -o prog   # a native binary
weir fmt --write file.weir        # canonical layout; `weir fmt --check .` for a whole tree
weir interface --bless file.weir  # write the package's `.iface` files
weir explain R-Loan               # a rule a diagnostic names: its statement, a program it rejects
weir fetch                        # clone the git dependencies, write weir.lock
weir bind --sym strlen string.h   # a C function as a linked extern; `--check f.weir h.h` checks them
weir lsp                          # language server for your editor
weir --help                       # every command; `weir <command> --help` for one
```

Every command that takes a file takes a surface file (`.weir`) or a Core W file (`.w`), and reports positions in the file as written.

### Help and version

| Invocation | Prints |
|---|---|
| `weir --help`, `weir -h`, `weir help` | one line saying what weir is, each command with a one-line description, and a pointer to `weir <command> --help`; stdout, exit 0 |
| `weir <command> --help`, `weir <command> -h`, `weir help <command>` | the command's description, its usage and a line per option; stdout, exit 0 |
| `weir --version`, `weir -V` | `weir <version>`, or `weir <version> (<commit>)` with the first 12 characters of the commit when the build was given one in the environment variable `WEIR_COMMIT` (`WEIR_COMMIT=$(git rev-parse HEAD) cargo build --release`) |

An unknown command prints ``weir: unknown command `x` `` and a pointer to `weir --help` on stderr, exit 2. A usage error prints one line saying what is wrong, then the usage of the command it was given to, on stderr, exit 2. What follows `--` is the program's, so `weir run f.weir -- --help` passes `--help` to the program.

### Exit codes

Every command uses the same codes:

| Code | Meaning |
|---|---|
| 0 | ok |
| 1 | diagnostics (errors; a warning alone never sets it) |
| 2 | a usage error, an unreadable file or manifest, or a program outside what the command takes |
| 3 | a run ended in a violation |
| 4 | inconclusive: fuel, depth, memory, a deadlock, a foreign effect with no model, or an exploration's budget |
| 5 | ill-formed (`--unchecked` only) |
| 6 | an `.iface`, a file's layout or a lockfile differs (`interface --check`, `fmt --check`, `fetch --locked`) |
| 7 | clang, git or the toolchain failed |
| 8 | unconformed (`explore --conform`) |
| 9 | a run, a test or a path ended in a halt or an unwind (a panic, an uncaught `Throw`) |
| 101 | weir's own bug: a panic, reported as `weir: internal error at …` |
| 130, 143 | `weir explore` stopped by SIGINT or SIGTERM: 128 plus the signal, as a shell reports one |

A run that ends `exit <n>` (`main` returning `ExitCode`, or `Exit.exit(n)`) exits with `n`, which may coincide with these: the outcome line tells them apart.

### Output

Diagnostics go to stderr in the layout `--format` names, which every command that prints diagnostics takes, `weir doc`, `weir bind --check` and `weir fetch` included (`json` only `weir check` and `weir elaborate`, below; the commands that print none, `explain`, `lsp`, `--version`, refuse it). A warning (design decision 91; today `S-Match`'s unreachable arm) is laid out as an error is, `warning[S-Match]` for `error[R-Edge]`, ordered by position among the errors. Neither layout has colour.

`human`, the default, prints per diagnostic, in order: a header `error[R-Edge]: <headline>`; `--> path:line:col`; the source lines of its span beside their line numbers with `^` under the span (a span over more than three lines shows its first and last line and `...` for the rest); the rest of the message; each note as `note: …` (scope ends, instantiation sites) with its own `-->` and excerpt, in a std module or a dependency too.
Then each fix as `help: <title>`, followed by its line as the fix leaves it, `+` under inserted text and `~` under replaced text, when the fix is one edit within one line. Every diagnostic ends with a blank line, so two are separated whichever command prints them.
The headline is the whole message when the header fits in 100 columns, else its first sentence (`diagnostics::split_headline`), which ends at the first `. `, `; ` or `: ` outside backticks and brackets whose head holds, outside backticks, a word that is not one of the nouns that only name a thing (`handler`, `field`, `function`, … : `` `add_proved` `` or `` `model` handler `X` `` is no sentence); what follows it prints under the excerpt after `= `.
Prose wraps at 100 columns, never at the terminal's width, so a pipe, a test and a terminal print alike; a code span is never broken. Carets count display columns: a tab is four, a wide character two (std::width's table). A control char or a bidirectional control (U+200E, U+200F, U+202A to U+202E, U+2066 to U+2069), which would make a terminal reorder the line under its carets, shows as U+FFFD, one column. A source line wider than the page is cut to the part around the span, `...` marking each cut.

`short` prints each diagnostic on one line, `path:line:col: error[R-Edge]: message`, then a `path:line:col: note: …` line per note and a `path:line:col: help: <title>` line per fix, at the place its first edit goes: the layout scripts read.

Diagnostics are buffered and reach stderr when the buffer fills or the command ends (src/main.rs), so in a terminal they show after what the command printed on stdout; `weir test` flushes them before its test lines.

A warning never changes a verdict, the elaborated program or an exit code: every command prints the program's warnings on stderr and proceeds as it would without them (`check` then prints `ok`; `run`, `explore`, `test`, `build`, `elaborate`, `kernel`, `query` and `interface` run as usual).
The warnings are `S-Match`'s arm no value reaches and the six that judge the program's own files, never std's or a dependency's (surface.md §12, design decision 91): `S-UnusedVar` (a binder nothing reads; `_x` is never reported), `S-UnusedImport`, `S-UnusedMut` (a handler field declared `mut` nothing writes), `S-UnusedItem` (a private item no root reaches, reported only of an accepted program), `S-UnusedHandler` (a `with` around a callback's call that never reaches its handler) and `S-ManualMap` (an `if let` or `match` that writes out `Option::map`, reported only of an accepted program).
No flag turns warnings into errors as Rust's `-D warnings` does: the Rust Design Patterns book lists `#![deny(warnings)]` as an anti-pattern, since a new lint breaks a build that compiled. A CI that refuses warnings reads `weir check --format json` and fails on a `"severity": "warning"`.

A run's report (`weir run`, and a native binary under `WEIR_RT=--report`) is, in order:

1. What the program wrote to the root `Stdout`; a last line without its newline is ended with one.
2. One result:
   - `outcome: value 42`, `outcome: unwind "m"`, `outcome: halt "m"` or `outcome: exit 1` (the program's status), then `trace: e1, e2`. Each root `Stderr` write is an event `stderr:<text>`, its final `\n` left out: `weir run` keeps `Stderr` in the trace and writes nothing to its own stderr, so a run's report is one ordered text.
   - `violation[<monitor>]: … at line:col`.
   - ``outcome: inconclusive (fuel limit exhausted: per-run limit n; raise it with `--max-fuel <n>`, or run it compiled, with no fuel: `weir build -O`)`` (`weir test`'s names `weir test --native`; under `--unchecked` the line ends after `--max-fuel <n>`), `outcome: inconclusive (<depth|memory|threads> limit exhausted)`, `outcome: inconclusive (deadlock)` or, when `main` names a foreign effect that has no `model` handler (core.md W-Root clause 6), ``outcome: inconclusive (no model: `main` names a foreign effect with no `model` handler, and the interpreter runs no C)``.
     A native binary's `--report` prints the deadlock, memory and threads forms.
   - `ill-formed: … at line:col` (unchecked only).

A panic's halt, through the root `Panic`, names where the user's code panicked: `outcome: halt "integer overflow" at 7:27` (`line:col` in the entry file, `<module file>:line:col` in another; a panic inside std is placed at the user's call into it).
A failed bounds check gives its values: `halt "index out of bounds: the len is 9 but the index is 9" at 7:27`.
A failed `assert_eq` gives both values the same way: `halt "assert_eq failed: left 1, right 2" at 5:5`.

### weir check

```text
usage: weir check [--lib] [--explain <line>] [--format human|short] <file.w|file.weir>
       weir check [--lib] --format json <file.w|file.weir>
```

Checks the program and prints `ok`, or its diagnostics on stderr in the layout `--format` names ("Output" above; the guards an R-Edge offers are listed only by `--format json` and the language server).
A dependency's modules are loaded whole, as `weir run` loads them, so the check reports what a run would refuse; only the embedded std is read from its committed `.iface` files.

**One module: `--lib`.** `weir check --lib m.weir` judges the module `m` and nothing else. Of the other modules of its package it reads the declarations and the committed `.iface` entries, never a `pub fn`'s body, so it takes about a second whatever the package's size.
An error inside an import is that import's: check it on its own, or check the program (its file with `main`, without `--lib`), which judges every module it loads.
An import whose `.iface` is missing, or has no entry or another signature for a function `m` calls, is one R-Interface at the `use` line that loads it, naming the `weir interface --bless --lib` to run; `m` is judged meanwhile as if the function did what its signature allows.
Whether an import's body still stays within its entry is not asked: its own check says so.
A dependency's modules, and a file in no package, have no such entries to trust: both are read whole.

| Option | Effect |
|---|---|
| `--lib` | check one module (above): the file needs no `main`, and its imports are read by their `.iface`. Without it, a file that has `pub` items and no `main` is told so: ``no `main` function (a library module: weir check --lib)`` A file with `#[test]` functions and no `main` is pointed at `weir test` instead, by `run` and `explore` too. |
| `--explain <line>` | print what the checker believed at `<line>`; does not combine with `--format json` |
| `--format human\|short\|json` | `human` (the default) and `short` are the text layouts of "Output"; `json` prints one document, `{"diagnostics": […]}`, with chains and fixes; each diagnostic's `"severity"` is `"error"` or `"warning"`, and the exit is 1 only when one is an error |

Exit: 0 `ok` (warnings, if any, printed on stderr before it), 1 diagnostics that include an error, 2 a usage error or an unreadable file.

A file in a package is also judged against its `weir.pkg` (syntax.md "Packages"): each `dep` line's ceiling, and the package's own `package <name> app with { … } lib with { … }`, the first bounding the effects of each `main`'s and `#[test]`'s capabilities and of its externs' rows, the second the rows of what it lets others run (R-Ceiling clauses 4–6; a `dep` line without a ceiling takes its package's `lib` one).

```sh
weir check --explain 143 examples/tour.weir
```

### weir run

```text
usage: weir run [--unchecked] [--coins <i>,..] [--explain-path] [--trace-steps]
                [--max-fuel <n>] [--io-faults <n>] [--weak <n>] [--dir <path>[:<name>]]..
                [--format human|short] <file.w|file.weir> [-- args..]
```

Checks the program, then interprets it on its default path and prints the run's report ("Output" above).

| Option | Effect |
|---|---|
| `--unchecked` | skip the checker: shows which monitor a rejection protects; the package pass still runs, so a stale `.iface` entry refuses the run with R-Interface, exit 1 |
| `--coins <i>,..` | replay a choice path (below) |
| `--explain-path` | print what each rare answer of the path did, before the result (below) |
| `--trace-steps` | print each machine step on stderr; the last before the result is `unfreed: n heap allocations` when a run that did not halt leaves boxes or raw allocations in the heap |
| `--max-fuel <n>` | the run's fuel (default 100 000 000) |
| `--io-faults <n>` | how many I/O failures the path's choices may inject (default 0) |
| `--weak <n>` | how many weak-memory deviations the path's choices may take (default 0; below) |
| `--dir <path>[:<name>]` | hand the program a host directory; repeatable |
| `-- args..` | the program's arguments |

Exit: 0 a value, 1 diagnostics, 2 a usage error, 3 a violation, 4 inconclusive, 5 ill-formed, 9 a halt or an unwind, `n` for `exit n`.
The program's standard output is captured and printed with the report after the run, so the program's `try_write` never fails; when printing the report fails, a run that would exit 0 ends by SIGPIPE for a pipe nobody reads (a shell's 141), else exits 9 after `halt "standard output: <error>"` on stderr, and any other status stands (decision 14690).

```sh
weir run examples/wc.weir -- README.md
```

**The program's world.** Arguments after `--` reach the program as bytes, through the root's `Env`.
The environment is the process's, a snapshot.
Files resolve beneath the working directory (`op_cwd`), and `weir run` reads and writes them.
The root's `Stdin` (`std::io`'s `read_line`, `read_to_end`) reads weir's stdin (`weir run file.weir < input`, `cmd | weir run f.weir`).
`sys_run(op_getrandom(b))` (`std::rand::OsRandom`) reads the host's entropy (`/dev/urandom`), so such a run is not reproducible.
Sockets run on the interpreter's loopback network of one host (docs/systems.md "Loopback network") whatever `WEIR_DEVICE` says, so a comparison with the host's network needs `weir build`.

**`--dir`.** `--dir path[:name]` hands the program the host directory `path` under `name` (default: `path` as written; the name is what follows the last `:`). `op_preopen(name)` opens it, and `std::fs::preopen(name)` over it; any other name is `EACCES`, which `preopen` answers as `Err(PermissionDenied)`, whether there is a directory of that name or not (R-Path clause 3). A path among the program's arguments needs no `--dir`: `std::fs::named(path)` opens it, absolute or through `..`, since it hands the directory it lies in. Exit 2 when `path` is no directory or a name repeats.

**Fuel.** A step of the interpreter pays one unit: a loop iteration, a continuation frame captured or restored, a strand of a fork's clock; each 8 KiB an operation allocates, zeroes or copies pays one more.
The interpreter runs two to five million steps a second, so `weir run`'s default of a hundred million is tens of seconds (25 to 36 s for a counting loop, a `Buf` loop and a recursive function, measured at `b598c14a9`); `weir explore` and `weir test` give each path a million.
`weir run --trace-steps` prints machine steps, which are not fuel units: to learn what a program spends, bisect `--max-fuel`. Each `enter fn` line carries `@depth`, so summing the lines under each callee of a function profiles its steps.
A run that spends it ends ``outcome: inconclusive (fuel limit exhausted: per-run limit n; raise it with `--max-fuel <n>`, or run it compiled, with no fuel: `weir build -O`)``, exit 4. A test's line under `weir test` names `weir test --native` instead; `weir run --unchecked`, whose program a build may refuse, names no compiled route, and `weir explore` and `weir test --explore` keep their per-path summary (below).
A native binary has no fuel and none of the interpreter's monitors, and works on the host's files where the interpreter writes an overlay: a long computation is built (`weir build -O`) or, for tests, run with `weir test --native`, which builds at `-O0`.

**`--io-faults`.** A device operation that can fail may be failed, with an errno, by a `device-fault` choice (docs/core.md §4); one path takes at most `n` of them. With the default 0 no path injects a failure. `weir explore --io-faults 1` runs, beside the paths without one, each path on which one operation fails; `weir run` takes a failure only when `--coins` replays a path that has it.

**`--weak`.** An atomic load may read a store older than the latest, one its thread does not know to be overwritten, by a `stale-read` choice, and a store may take its place in its cell's order before a later store its thread does not know, by a `store-order` choice (docs/core.md §4 *Weak memory*).
Each such deviation, however far back it goes, counts one, and one path takes at most `n`. With the default 0 every load reads the latest store, the sequentially consistent interleavings. `weir explore --weak 1` runs, beside those, each path on which one load or store deviates; a `SeqCst` access never does.

**`--coins`.** A choice path is written as `weir explore` prints it after `coin:`: the 0-based indices of its `true` answers, increasing (spaces around them allowed); every other answer, and every one past the last index, is `false`; `(none)` or the empty string is the path with none.
After a `p` come the pause points of a searched world's tasks, an index space of their own, increasing too: `7,13,p2` pauses the task at the third pause point (docs/systems.md §21.17).
After a `w` come the weak-memory choices, a third index space: `0,2,w1,w2` reads, at the second such choice, the store two before the latest. A path with `w` items replays with at least as large a `--weak` as it has `w` items, which `weir run` and `weir test` raise to on their own.
Index `N` is the steps' `choice #N` and `--explain-path`'s `#N`; pause index `N` is their `choice #pN atomic-preempt` and `#pN`; weak index `N` their `choice #wN stale-read` (`store-order`, `older` for each step further back) and `#wN`.
Anything else exits 2 naming the item.
`weir test --coins <test>=<path>`, the playground's Trace menu and a native binary's `--coins`/`--coins-file` read the same form.

**`--explain-path`** prints `rare arms: n` and a line per rare arm before the result (docs/systems.md §21.4):

- its answer's index;
- the draw: `fault`, `delay`, `pick` or `part` of `std::rand::Draw`, else `coin`, `choice` or the scheduler's choice;
- what it did to its operation: `send failed (ECONNRESET)`, `recv short: 3 of 4 bytes`, `recv completed ahead of 1 older op(s)`, `ran ahead of 1 task(s) due at the same time`, `the fault point fired`;
- for a simulated disk, at the file op it decided (docs/systems.md §21.14): `the machine crashed before sync`, `write_at failed (ENOSPC)`, `the crash tears the next unsynced item`;
- for a pause, by its `p` index: `#p0 preempt: the other ready tasks ran after this load`, `… this critical section`, `… this call`;
- for a weak-memory choice, by its `w` index: `#w1 stale-read: the load read the store 2 before the latest`, `#w0 store-order: the store went before 1 later store(s) its thread did not know`;
- where, in the program's frames, std's left out: `replica.weir:17:15 in send_all ← answer (replica.weir:60:5) ← task (replica.weir:175:69)`.

Under a crash or a failed sync a line follows for each unsynced change it settled, in the simulated tree's names: `    lost: 2 bytes written at 0 to disk0/log`, `    lost: the rename of disk0/tmp to disk0/data`, `    kept: …`, `    torn: 4 bytes written at 0 to disk0/f: the first 2 on the disk`, and `    not durable: …` after a failed sync.

### weir test

```text
usage: weir test [--explore | --native] [--max-paths <n>] [--max-fuel <n>]
                 [--total-fuel <n>] [--jobs <n>] [--weak <n>] [--coins <test>=<i>,..]..
                 [--filter <text>].. [--dir <path>[:<name>]].. [--format human|short]
                 [<file.w|file.weir|dir>] [-- args..]
```

Checks the program once as a library (no `main` needed), then runs each `#[test]` of the program's own package as the entry of its own run; a dependency's tests never run.
A directory (default `.`) loads every module of the package at or above it, as `weir doc` does.
Prints `test <name>: ok`, `FAILED` with the result, or `not run` with the error that keeps it from running (below), then `<n> tests: <p> passed, <f> failed`, where `<n>` counts the tests `--filter` selects; the line goes on `, <k> not run` when a test was not run, and `, <k> filtered out` under `--filter`.

**Doc tests.** After the `#[test]`s, each ` ```weir ` (or untagged) block of a doc comment in those files is run as a program of its own (surface.md §15): a whole program with its own `use` lines and `fn main`, loaded from an entry at the package's root (else beside its file), run once on the interpreter within `--max-fuel`, reading the working directory's files and writing an overlay as a test does, so a block that reads a file passes or fails by the directory `weir test` runs in, not by its file's.
Its line is `doc <item> (<file>:<line>): ok`, the line its fence opens at, or `FAILED` with the `//> ` lines it expected and what `weir run` printed (human, in the block's own positions, whatever `--format` says: a footer is `weir run`'s output), or its diagnostics or its run at the file's lines, in `--format`'s layout; the summary reads `<n> tests (<d> doc): …`.
`--filter` matches the name as a substring, so `--filter area.weir:1` selects a block at line 19 too; the closing parenthesis makes it exact, `--filter 'area.weir:1)'`.
` ```weir no_run ` is checked and not run; ` ```weir error R-Loan ` must be refused, in the block itself, by exactly the rules named. A first word starting with `weir` in any case or holding a comma or a brace, or other words after `weir`, fail the block. A program with errors runs none (`not run: the program has errors`); a parse error, which keeps every test from running, prints only its diagnostics.
Under `--native`, `--explore` and `--coins` none runs, their output being `weir run`'s: the summary goes on `, <d> doc tests not run under --native`, and the exit is the `#[test]`s' alone, 0 for a file with doc tests only.

**Around errors.** A program with errors prints every diagnostic `weir check` prints, then still runs each test no error touches: a test runs only when no error is the program's and none lies in the body of an item the test reaches.
Its reach is every item the checks of its declaration and body read, transitively: the functions it calls, the handlers its `with`s install (their clauses and `finally`), every `impl` of a trait it uses canonically, the types it names with their drop bodies, the `const`s it reads; a variable names an item only where no local or parameter binds its name. This is the reach by which a `const`'s initialiser is run at compile time, and the check reads nothing outside it, so a test that runs is judged as in an accepted program.
The program a test runs is the program written: when elaboration removes any declaration (surface.md §1 "Errors of every phase"), what is left may resolve a name to another item (a trait's associated `const` or method, a built-in function), so no test runs.
Every test the program declares is listed, one the elaboration removed too.
A blocked test prints `test <name>: not run: ` and the first error that blocks it: `it has an error: <rule> at <file>:<line>:<col>`, ``it reaches `<item>`, which has an error: …``, `the program has an error no test runs around: …`, ``it reaches `<item>`, which the errors above left without its body`` (a function reading a `const` whose initialiser reaches a body with an `S-` error), `the errors above removed declarations, so a name may resolve to another item`, or `the errors above removed it`. Each error names a printed diagnostic. Each error class:

| Error | Blocks |
|---|---|
| `S-Parse`, `S-Module`, an `S-` error at no item, a prelude name redeclared; a `.w` file's parse error | every test: no Core W exists, and only the diagnostics print |
| another `S-` error in the body of a function, method or provided trait method, when elaboration removes no declaration for it | the tests reaching that function, elaborated without its body |
| an `S-` error that removes a declaration: one in a signature, a declaration or a trait `impl`, an `S-Cap` anywhere, or one in a body some `const` initialiser reaches (the `const` is removed, an associated one with its whole `impl`, and whatever reads what is removed) | every test, each printing `not run`, a removed test among them |
| a `W-` or `R-` error in a body: a function's, a handler clause's or `finally`'s, a drop's, a `const`'s initialiser, an extern's model | the tests reaching that item |
| a `W-` or `R-` error in a declaration: a signature (R-UnusedCap, a test's W-Root), a type, an effect, a trait, an `impl`'s header (R-Canon coherence), a name declared twice (W-Name, under which no body is checked) | every test, each printing `not run` |
| a check error at no item; a package's (R-Interface, R-UnsafePackage) | every test, each printing `not run` |

`--explore` and `--native` run the same tests. `weir run` and `weir build` run nothing of a program with an error.

| Option | Effect |
|---|---|
| `--explore` | explore every path of each test; excludes `--native` and `--coins`; it explores `#[test]` functions only, a `main` program is explored with `weir explore` |
| `--native` | build each test as a native binary's root function at `-O0` and run that once, on `WEIR_DEVICE`'s backend, with no fuel |
| `--max-paths <n>`, `--total-fuel <n>` | each test's exploration budget, with `weir explore`'s defaults |
| `--max-fuel <n>` | each test run's or explored path's fuel (default 1 000 000), not their total |
| `--jobs <n>` | as `weir explore`'s |
| `--weak <n>` | the weak-memory deviations each run or explored path may take, as `weir run --weak` (default 0) |
| `--coins <test>=<i>,..` | replay a choice path in the named test, as `weir run --coins` does for `main`; repeatable, one per test; a name no test has, or one `--filter` leaves out, exits 2 before any test runs |
| `--filter <text>` | run only the tests whose name, as the report prints it (`demo::util::parses` in a package), contains `<text>`; repeatable, and a test runs when it contains any; exits 2 before any test runs when no test matches |
| `--dir <path>[:<name>]`, `-- args..` | as `weir run`'s; the directory is reached through the overlay |

Interpreted, every test and path starts from the working directory's files as the run first read them and writes only an overlay, as `weir explore`; `--native` binaries on a real backend write the host's files.

Exit, the first that applies: 1 diagnostics (also when tests ran around them, a plain or `no_run` doc test that does not check, and a doc test with an error in a file it imports), 2 no package above a directory, a `--filter` no test matches or a `--coins` naming no test that runs, 3 a violation, 9 an unwind or a halt (or a doc test whose output differs, an `error` block refused otherwise or not at all, an invalid info string), 4 an inconclusive run, else 0 (all passed). `--native` also exits 2 for a test outside the native slice and 7 when clang or I/O fails.

```sh
weir test examples/wc.weir
weir test --explore --filter retry --filter backoff .
```

### weir explore

```text
usage: weir explore [--unchecked] [--conform] [--stop-on-failure] [--max-paths <n>]
                    [--max-fuel <n>] [--total-fuel <n>] [--jobs <n>] [--io-faults <n>]
                    [--preemptions <n>] [--weak <n>] [--checkpoint-memory <MiB>]
                    [--progress <s>] [--reduction none|sleep-sets]
                    [--sample|--grow <seed> [--deviations <n>]]
                    [--dir <path>[:<name>]].. [--format human|short]
                    <file.w|file.weir> [-- args..]
```

Runs every `coin()`, `choice(n)` and scheduler path of the program, then prints each outcome with its path count.

| Option | Effect |
|---|---|
| `--unchecked` | skip the checker |
| `--conform` | print each run step outside the check's run-order graph: `unconformed: …` with its `--coins` |
| `--stop-on-failure` | stop at the first path that ends in a halt or an unwind, and print it (below) |
| `--max-paths <n>` | the paths run (default 100 000) |
| `--max-fuel <n>` | each path's own fuel, as `weir run --max-fuel` (default 1 000 000) |
| `--total-fuel <n>` | what the paths spend together (default 1 000 000 000) |
| `--jobs <n>` | run `n` paths at once on as many threads (default: the machine's cores; 1 under sleep sets or `--conform`), with the same paths, order and output as one at a time |
| `--io-faults <n>` | how many I/O failures one path's choices may inject (default 0); see `weir run` |
| `--preemptions <n>` | how many times one path may switch from a runnable simulated thread to another that did not block or end (default 2; context bounding, docs/core.md §4) |
| `--weak <n>` | how many weak-memory deviations one path may take (default 0); see `weir run` |
| `--checkpoint-memory <MiB>` | the copies of run state paths resume from, held at once, each counted as what it alone keeps alive (default 1024; 0: every path runs from the start). A path resumes from a copy of its parent's state taken before it deviates, on any thread; the paths, their order and the output are the same at any value. The process can hold more: values copies share with runs that drop them are not counted (Raft at `--jobs 4`: 1.14 times a 1024 MiB room, 3.7 times a 64 MiB one; docs/research/explore-checkpoints.md §10) |
| `--progress <s>` | a line on stderr every `s` seconds: ``explore: <n> paths in <t> s, at most <d> deviations on a path, <k> inconclusive, <c> checkpoints held (<m> MiB)`` (default 10 when stderr is a terminal, else 0: none) |
| `--reduction none\|sleep-sets` | `sleep-sets` cuts paths that only reorder commuting transitions, counted as `pruned` (default `none`) |
| `--sample <seed>` | run the default path, then paths drawn from `<seed>` (below) instead of every path; excludes `--reduction sleep-sets` and `--conform` |
| `--grow <seed>` | as `--sample`, by generations: most paths grown from an earlier path's run by one more deviation (below); excludes what `--sample` excludes, and `--sample` |
| `--deviations <n>` | with `--sample` or `--grow`: the most deviations a drawn path takes (default 3) |
| `--dir <path>[:<name>]`, `-- args..` | as `weir run`'s; the directory is reached through the overlay |

Exit: as `weir run`; 4 when a budget ran out; 8 when every path ended but a step was unconformed; 9 when `--stop-on-failure` found a path; 130 or 143 when SIGINT or SIGTERM stopped it.

```sh
weir explore --stop-on-failure examples/bank/search.weir
```

One `#[test]` is explored by `weir test --explore --filter <name>`, which takes none of `--reduction`, `--preemptions`, `--io-faults` or `--stop-on-failure`: for those, explore a copy of the program whose `main` calls the test's function.

**What `(all)` leaves out.** `paths: n (all)` is every path within the bounds above, on the simulated device. Its time passes only when no task can run, so a timer never ends while another task still computes: of `net.sleep(5)` beside a task that on a machine runs for longer than that, no path shows the order in which the sleep ends first (docs/core.md §4 *Device clock*). Write the work's length as a `sleep` of its own, or run the built program.

**Budgets.** A path that spends its own fuel is counted inconclusive, and the summary says so: ``outcome: inconclusive (<k> of <n> paths exhausted fuel, depth or memory, or deadlocked; <j> out of fuel: per-path limit n; raise it with `--max-fuel <n>`)`` (the part after `;` when some ran out of their own fuel).
The default total is a thousand paths at the default per-path fuel, sized for `Draws::Search(2)` over a `net_world` program the size of tutorial lesson 25's, whose 8288 paths it runs whole.
The total is checked between paths, so the last path may overrun it by its own fuel; raising `--max-fuel` alone does not raise the total.
A budget that runs out ends the exploration inconclusive (exit 4) with ``budget: the path budget (<n> paths) ran out first; raise it with `--max-paths <n>` `` or ``budget: the total fuel budget (<n> fuel over all paths) ran out first; raise it with `--total-fuel <n>` ``, the inconclusive paths if any, then `partial: <k> of <n> paths end in an outcome` and the outcomes of the paths it ran.

**Files.** Every path starts from the working directory's files as the run first read them and writes only an in-memory overlay that ends with the path, so the host's files are never written (docs/systems.md §11.13). `sys_run(op_getrandom(b))` reads the simulated device's fixed stream (docs/core.md §4 "Device entropy"), and `Stdin` is an input at its end (`std::program::SimStdin` scripts one). The same holds for `weir test`.

**Interrupted.** SIGINT (Ctrl-C) or SIGTERM (what `timeout` sends) stops the exploration once the path running ends (with `--jobs`, once each worker's path ends; the results of paths run ahead of their turn are dropped), and it prints what it reached, exit 128 plus the signal; a second signal ends it at once, printing nothing. The report is the budget's, with the signal for the budget line:

```text
paths: 1234 (interrupted by SIGTERM), inconclusive: 0
depth: at most 3 deviations on a path, every path with fewer than 3 run
checkpoints: 12 held, 480 MiB
partial: 1234 of 1234 paths end in an outcome
  value 0: 1234 paths
```

`depth` is the most deviations (below) of a path run; under `--stop-on-failure`, which runs paths fewest deviations first, every path with fewer than that ran, so a search interrupted at depth `d` is exhaustive below `d`.

**`--stop-on-failure`** runs the paths with the fewest deviations first.
A deviation is a `true` answer that does not move a `choice(n)` chain on, so under `std::sim`'s `Searched` exactly a rare arm; a `std::sim` world under `Draws::Search(f)` makes its draws such choices (docs/systems.md §21).
At the first path ending in a halt or an unwind it stops and prints the path's `coin:`, its rare arms as `weir run --explain-path` prints them, and its run as `weir run --coins` prints it (exit 9).

**`--sample <seed>`** draws its paths instead of enumerating them (decision 8600; docs/research/explore-steer.md).
Each path after the default one deviates at 1 to `--deviations` of the default path's answers, the count drawn uniformly, each answer drawn by first drawing a class uniformly, the `Draw` op the choice answers with the program's own function that performed it (a crash point, a failed `recv`, a delivery order), then one of that class's answers.
A class met 48 times is drawn as often as one met 900 times, so a rare kind of fault is not drowned by the scheduler's choices; a path drawn before is not run again.
The draws depend on the seed and the default path alone: the same seed runs the same paths in the same order with the same output at any `--jobs`, and a failure prints coins `weir run --coins` replays.
It ends at a failure under `--stop-on-failure`, at a budget, or once 10 000 draws in a row gave paths it ran (exit 4, `budget: the sample drew only paths it had run`); a pass proves nothing beyond the paths it ran.

**`--grow <seed>`** draws by generations of 64 paths, each drawn once the paths before it ran (decision 8604; docs/research/explore-steer.md §6).
The first holds single deviations drawn as `--sample` draws them; each later one 16 such, then 48 grown: a parent drawn uniformly among the paths run so far with fewer than `--deviations` deviations and a choice that may deviate among their next 32 after their last deviation, then one more deviation there, a class of those choices then one of its answers.
A second fault that matters lies in the window the first one opened, at choices the parent's run made, which the default path may not.
A generation reads only the paths before it, in path order: the same seed runs the same paths in the same order with the same output at any `--jobs` and `--checkpoint-memory`.

```sh
weir explore --stop-on-failure --max-fuel 50000000 --grow 1 --deviations 2 examples/raft/find_vote.weir
```

### weir build

```text
usage: weir build [-O[0|1|2|3|s|z]] [-g] [--remarks[=all]] [--target-cpu <cpu>]
                  [--target-feature +<f>|-<f>,..].. [--tsan] [--confine]
                  [--whole | --parts <n>] [--parts-copy <percent>]
                  [--assume-claims | --check-claims] [--link-lib <name>].. [--emit-llvm]
                  [--instances] [--cost-report[=json]] [--manifest <path>]
                  [--lib shared|static [--header <path>]] [-o <out>]
                  [--format human|short] <file.w|file.weir>
```

Checks the program and compiles it, inside the native slice, to a native binary through clang. The `weir` written in Weir, on Linux, does so above `-O0`, and needs no clang at `-O0`. Of a large program it runs several clangs at once, by the processors and the memory it may use, and the program is the same however many. Where it finds none it optimises by its own backend, whose program may be slower, and a line on stderr says so. What each flag does there is in docs/selfhosting.md "What `weir build` makes".

| Option | Effect |
|---|---|
| `-O` | clang's `-O2`, the program's loops aligned to 64 bytes |
| `-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-Oz` | clang's level of that name, for the program and the runtime; `-O0` with none, and the last one given wins. `-O1` and `-O3` align loops as `-O` does; at `-Os` and `-Oz` every function of the program carries `optsize` (and `minsize` at `-Oz`), as clang's C front end marks C's, and no loop is padded. No level changes what a program prints or allocates (design.md §10.3): `-Ofast`, which changes floating-point results, is not taken, and `-Og` is clang's `-O1` |
| `-g` | DWARF 4 line tables in Weir lines (the runtime's C at DWARF 5), code `-O` inlines keeping its own lines: C `main` is an artificial function at the first line of the entry it calls (`tests/native/debug.rs`). `addr2line`, `llvm-symbolizer` and `perf report --sort srcline` read them; where perf's default line lookup names no line, `--addr2line-style addr2line` does |
| `--remarks[=all]` | above `-O0` only, and what LLVM did at the level given (clang's `-O1` vectorizes only a loop that asks for it): each loop of the program's own files the vectorizer met, at its Weir line, and each direct call of an `#[inline(always)]` function LLVM kept as a call (its callee compiled with CPU features the caller lacks, or a recursion), at the call's Weir line with the reason; `=all` adds std's. A call through a function value or `dyn` is never listed |
| `--target-cpu <cpu>`, `--target-feature +<f>\|-<f>,..` | clang's `-march`/`-mcpu` and target features, for program and runtime; `--target-cpu` once, `--target-feature` repeatable. (below) |
| `--whole`, `--parts <n>` | one clang compiles the program, or at most `n` do, each a part of it; `--parts 1` is `--whole`, and another count beside it exits 2. With neither, a large program is cut by its size: up to 6% slower than whole, and built in a half to a ninth of the time. Ship with `--whole` ([selfhosting.md](selfhosting.md#the-speed-of-what-it-builds) has the measurements). The self-hosted `weir` alone has these and `--parts-copy`, above `-O0` and not with `--tsan` or `--emit-llvm` (exit 2) |
| `--parts-copy <percent>` | the most copies a part gets of other parts' functions, to inline them, by its own size: 150 where nobody says. With 0 a build takes 25 to 90% of the CPU time, and the program 1.4 to 2.1 times the cycles |
| `--tsan` | build with ThreadSanitizer |
| `--confine` | the binary has the kernel refuse what the program's root authority lacks (below); Linux on x86_64 and aarch64, not with `--tsan` (exit 2) |
| `--assume-claims`, `--check-claims` | what the binary does with the facts the checker proved of a function's values (core.md §1.3, design decision 94). Without either, ranges are stated, as `range` attributes and `!range`; `--assume-claims` adds each relation between two values as an `llvm.assume`; `--check-claims` tests every claim instead, relations and each result at its returns too, halting `a native claim failed` naming the function and claim (`tests/native/claims.rs`). They exclude each other (exit 2) |
| `--link-lib <name>` | link the library `lib<name>` (clang's `-l<name>`, found on the linker's search path, which `LIBRARY_PATH` extends), for the symbols linked externs call (syntax.md, W-Link); repeatable. libc is always linked, and libm whenever the program calls one of its functions (`--as-needed`), so `strlen`, `memcmp` or `fabs` need none. A symbol no linked library defines fails the link, exit 7 |
| `--emit-llvm` | write the LLVM IR text (`.ll`) instead of a binary, on stdout without `-o` (`-o -` writes a file named `-`); does not combine with `--remarks`, `--target-cpu` or `--target-feature`, and holds no target's instruction: `simd_lookup16` is the generic form any target compiles (core.md §1.3), and every instance given a CPU feature capability carries its `"target-features"` (below). The IR is written before optimisation (every local an `alloca`): read a hot loop in `objdump -d` of the `-O` binary |
| `--instances` | print every item's native instance count; without it a note on stderr names an item with more than 64 under one choice of its type arguments, the instances closure literals and handler tuples make and a `dyn` parameter folds into one (those a generic's type arguments make are not counted towards the note) |
| `--cost-report[=json]` | print on stdout what each function instance of the lowered program costs: its control kind, whether it allocates, its frame and where the frame's bytes come from, allocation sites, bounds checks, block moves and instance count (below). With `--emit-llvm` it needs `-o` (exit 2), since the IR would be on stdout; the IR and the binary are the same with or without it |
| `--manifest <path>` | also write the build's manifest to `<path>`: its root authority, the trusted code `main` reaches and the options it was built with (below); not with `--emit-llvm` (exit 2). Spelled as `-o` and `--link-lib` are, a long option taking a path, since it is a second output beside the binary |
| `--lib shared`, `--lib static` | a library of the program's `export "C" fn`s for a C host, not an executable (below); Linux, not with `--confine` (exit 2) |
| `--header <path>` | with `--lib`: also write the library's C header |
| `-o <out>` | the output (default `a.out`; of a library `lib<name>.so` or `lib<name>.a`) |

**`--target-cpu` and `--target-feature`.** Before emitting, `weir build` asks the same clang which instructions the target has, from its predefined macros under these flags (`clang <flags> -E -dM -x c /dev/null`: `__SSE2__`, `__SSSE3__`, `__SSE4_1__`, `__SSE4_2__`, `__AVX2__`, `__BMI__`, `__BMI2__`, `__AVX512F__` and its kin, `__aarch64__` with `__ARM_NEON`), once per process, and emits `simd_lookup16`, `simd_madd`, `simd_saturating_madd` and `mask_all` as those instructions (core.md §1.3, decisions 7490, 7515, 7516): the result is the same on every target, only the instructions differ.
Without the flags the target is clang's default, on x86-64 the baseline, which has no `pshufb`, `pmaddubsw` or `ptest`.

**Inline hints** (docs/syntax.md). Under `-O`, `#[inline]`, `#[inline(always)]` and `#[inline(never)]` mark every instance of their function or clause `inlinehint`, `alwaysinline` and `noinline`, replacing the build's own choice for that unit; without `-O` the build drops them. A hint never fails a build: LLVM keeps a call it cannot inline, and `--remarks` lists the kept calls of an `always` function.
`always` is held to three rules, and a mark they remove is inlined as `#[inline]` instead (LLVM's own threshold then decides), which every `-O` build says on stderr, one note a function (the first ten, then how many more), with or without `--remarks`; none when nothing is demoted:
1. *a recursion*: every `always` function that calls itself through other code inlined at every call (`a` calls `b`, `b` calls `a`, both `always`, or through a `tail` clause or a `with` body) loses its mark, since LLVM inlines such a recursion around until each function calls itself; one calling only itself, or reaching itself through a function with no `always`, keeps it;
2. *one function*: the `always` functions inlined into one function may add at most 4,096 lowered statements to it (a chain of `always` helpers each calling the next at two sites doubles at every level); past it, the `always` function whose demotion removes the most from that function loses its mark, until it is within, functions taken callees first;
3. *the program*: over every function not inlined, they may add at most 16,384; past it, the one whose demotion removes the most from the total loses its mark, until it is within.
Ties go by the functions' names, then where they are declared, never by the order the build met them, so reordering two calls moves no demotion.

```text
note: `h9` at cliff.w:56 is inlined as #[inline], not #[inline(always)]: inlined at every call it would add 4830 lowered statements to `h8` (cliff.w:50), whose `always` callees add 4830, past the budget of 4096
note: `m0` at ring.w:2 is inlined as #[inline], not #[inline(always)]: it calls `m1` (ring.w:19), which reaches it again, and LLVM inlines a recursion of `always` functions around without end
note: `big` at callers.w:2 is inlined as #[inline], not #[inline(always)]: inlined at every call it would add 24240 lowered statements over the program, whose `always` functions add 24240, past the program's budget of 16384
```

**`--cost-report`**. What the compiler decided each function instance costs, read from lowering's own records and the lowered program before LLVM: nothing is estimated, and what lowering cannot say is `unknown`. Every unit is listed: functions, clauses, `finally` blocks, drop glue, closures, `with` bodies, tasks and the helpers lowering makes; the program's own files first, then std's and the prelude's (`<std>/…`), then units with no line, each group sorted by file path, then line, then name.
Each unit is named by its item (`Counts::add`, `drop std::buf::Buf`, `Quota.alloc`), a closure, `with` body or helper by its kind and first line (`closure@wc.weir:90`); an item with several instances gets `#1`, `#2`… in the order of their specialisations, which its first line prints. Every line starts with that name.
The gate is the verdict line, `<unit> allocates: no`, `yes` or `unknown (<why>)`: `no` when the unit has no allocation site, no unit it reaches has one, and every call on the way was followed; `yes` when one of them has a site; `unknown` naming the nearest call the walk could not follow and the unit making it: a call through a closure value, which names no unit; a call of a linked extern (`extern `labs``); a suspending perform whose clause lowering made no instance of. A `dyn` call is followed to every literal its dispatcher calls.
Each instance has its own lines, so a gate on an item matches every `#k`: after `weir build --cost-report -o p p.weir > cost.txt`, `grep -Eq '^tally(#[0-9]+)? allocates: ' cost.txt && ! grep -E '^tally(#[0-9]+)? allocates: ' cost.txt | grep -v ' allocates: no$'` succeeds when every instance of `tally` allocates nothing. `allocs: 0` alone says only that the unit's own code has no site: a call that allocates is the callee's site.
Per unit, one fact a line: the unit (kind, declaration, specialisation: type arguments, capability tuple, closure literals); `kind`: `plain`, `in-place clause` (called where its op is performed: `tail`, `fallible`, `terminal`, or a tail-resumptive `linear`/`once`), `drive clause` (run by its handler's drive) or `suspending` (a step function with a frame);
`suspends`: for a suspending unit, its own first suspension (a perform of a suspending clause's op, a `with` passing its body's suspension outward, a `par` branch waiting), else the first suspending call it makes, followed `via` the units on the way to that op; `frame`: the frame's bytes and alignment, as LLVM lays out the frame struct;
`frame-start`: each place the frame is started, by which unit, and where its bytes are, with what is asked for: the caller's call area (one region of the caller's frame or stack, shared by all its calls), a local of the caller (a `with` body's or `par` branch's frame), a block of the runtime's frame pool per call (its size class, `a 224-byte block`; past 16384 bytes a block of the root heap), chunks of a backing per call (an arena, a pool, a user `Alloc` handler instance; never the root's), or `chosen at run time` (a task's frame: its slots table's backing, else the frame pool);
a chunk-backed frame asks for one 2048-byte chunk (`1 chunk of 2048`), and one larger than a chunk or aligned past 16 bytes for its size rounded up to whole chunks in one request (`3 chunks of 2048 in one request`);
`allocs`: the count of the unit's own allocation sites, then one `alloc` line each, what it asks for at a line through the allocator it resolves to: an `Alloc` op (`alloc`, `free`, `resize`, and `slots table` for a table's state at `slots[c]()`), statically resolved always (a native build resolves every `Alloc` to an instance: the root heap, an arena, a pool, `handler `Quota[Alloc]``); a frame with its size and the blocks it asks for (`frame 6016 bytes, 3 chunks of 2048 in one request`);
or a runtime entry point that takes or gives back blocks, by its C symbol: through the backing it is passed, or its arena's, pool's or slots table's (`weir_rt_slot_new`, growing the table's slot chunks), or `runtime` for a table of the runtime's own grown from the root heap (`weir_rt_slot_submit`, `weir_rt_par`, `weir_rt_comm`);
`allocs-reached`: the sites of the units it calls, starts, makes closures of, runs the clause of through a suspending perform or hands the runtime as glue, transitively, and in how many units;
`bounds`: the index and slice sites tested at run time (a `[p]` built-in site, and a `panic_bounds` arm of a bound std's checked accessors test) and the count with no test (the checker entailed the bound from the facts, or the proved form was written), then one `bounds-check` line per line with its sites. Not bounds: overflow, division and shift checks, and a pool's stale-handle check (`gen_get`, `gen_free`);
`copies`: the block moves the IR states of more than 64 bytes (`llvm.memcpy`/`llvm.memmove`: a move, store, field, frame argument or result of a value in memory, a `memmove` of a length known only at run time) and each value passed `byval`, which LLVM copies; `instances`: for an item with more than one, its count, as `--instances` prints it, and the most under one choice of its type arguments.
A `totals:` line ends the report: instances, suspending ones, allocation sites, retained and proved bounds checks, block moves.
Not reported: what LLVM does after (`-O` inlining, a plain function's stack frame, a `byval` copy it elides), an arena's chunk refill as a site of its own (it is the arena's `alloc`), the runtime's harness memory (`WEIR_RT=--report`'s trace, a halting message), and the `with` that installed a handler instance.
`=json` prints the same facts as one object, `{"file", "copy_threshold", "functions": [unit], "totals": {"instances", "suspending", "alloc_sites", "retained_checks", "proved_checks", "copies"}}`, each `at` `{"file", "line"}` or `null`, each `unit`:
`{"name", "symbol", "item", "unit", "spec", "at", "instances": {"total", "per_type_arguments"} | null, "allocates": {"verdict": "no" | "yes" | "unknown", "why": string | null}, "allocs_reached": {"sites", "instances"}, "kind", "suspends": {"what", "at", "via": [name]} | null, "frame": {"bytes", "align", "starts": [{"by", "at", "backing", "per_call", "count"}]} | null,`
`"allocs": [{"op", "at", "by", "count"}], "bounds": {"retained": [{"at", "sites"}], "proved"}, "copies": [{"how", "at", "bytes"}]}`: `symbol` is the unit's name in the IR (its frame's type is `%s.sframe.<symbol>`), `why` is set for `unknown` only, a start's `per_call` is `null` where chosen at run time, a copy's `bytes` `null` for a run-time length.

**`--manifest`** (systems.md §26.7). The binary's assumption ledger: what its safety rests on beyond the checker, as this build computed it. Text, one fact a line (a section header at column 0, then `  <key> <value>` lines, a key repeated per entry, `none` when it has none), in a fixed order, so two builds' manifests diff line by line.
`program`: the entry file, its package, the compiler (`weir --version`), the SHA-256 of each source file that is not std's or the prelude's, and the build's options (`profile`, `parts` where a flag set how clang was given the program, `debug-info`, `sanitizer`, `claims`, `cpu`, `target-features`, `cpu-features-assumed`: the prelude's CPU features the target has, which the binary requires; `link-libs`).
`root authority`: the effects `main` takes from the root (of a library: its kind and name, and what each export takes), the device classes its lowered ops add up to (systems.md §26.2, computed with or without `--confine`), and whether this binary has the kernel enforce them (`--confine`) or only lists them.
`trusted code reached from main`, from the units the lowering instantiates: `unsafe-program`, `unsafe-dependency` and `unsafe-std`, each file with its count of `unsafe` blocks; `linked-extern`, each with its symbol, declared row and line; `foreign-effect`, each effect `main` takes whose `link` handler the root installs; `extern-row`, each unlinked extern with a declared row.
`checked` is a fixed account of what is checked and by what (docs/guarantees.md); `not computed here` names what the build does not know: whether the program is inside the Lean model's certified fragment (`just certify <file>`) and the paths a held `files` class reaches.
The manifest has no JSON form. An unwritable path exits 7 after the binary is built. `weir build --confine --manifest m.txt tests/native/confine_files.weir` writes (digest shortened):

```text
weir build manifest
program
  entry tests/native/confine_files.weir
  package none
  compiler weir 0.1.0
  source tests/native/confine_files.weir sha256 e84aed21…
  profile -O0
  debug-info none
  sanitizer none
  claims stated
  cpu clang's default
  target-features none
  cpu-features-assumed none
  link-libs none
root authority
  main-takes Sys, Panic
  device-classes files
  enforced yes (--confine: seccomp, Landlock)
trusted code reached from main
  unsafe-program none
  unsafe-dependency none
  unsafe-std none
  linked-extern c_open link "open" with {} at tests/native/confine_files.weir:7
  foreign-effect none
  extern-row none
checked
  verdict `weir check` accepted the program: its elaborated Core W satisfies every rule of docs/core.md §3
  backend the native code's only evidence is the differential of the interpreter against native binaries (tests/native.rs); no proof covers lowering, LLVM or clang
  guarantees what each guarantee rests on, proved, model-diffed, monitored or rules only: docs/guarantees.md
not computed here
  certified whether the program is inside the Lean model's certified fragment: `just certify <file>`
  paths the directories a held `files` class reaches are the working directory, the `--dir` preopens and the directories of the paths its arguments name, known only then
```

**`--lib`** (core.md W-Export; `examples/embed/`). C, or what can call C, links or loads the library and calls its exports, on any thread, with no call to start it. The file needs no `main`; one it has is not compiled, so it can play the host under `weir run`. `<name>` is the package's name, or the file's in no package, and must be a C identifier (exit 2).
- *What is in it.* The exports, whatever they reach, and as much of the runtime. `nm -D` shows the exports alone; no other name of the library, a `static` with a `link` among them, is there for a host to use or to collide with. Two libraries of Weir go into one process, each with a runtime of its own.
- *What it leaves alone.* It sets no signal handler, reads no environment variable (`WEIR_RT` and `WEIR_CPU` among them), tunes no `malloc` and leaves no thread behind. `Stdout` and `Stderr` are the host's `stdout` and `stderr` of C.
- *A panic* that nothing catches, `Fatal` and `Process.abort` call `void <name>_panic(const uint8_t *msg, size_t len)` if the host defines it, then `abort()` if that returns. With none the message goes to stderr, `stats: halt "integer overflow at 8:5"`, before `abort()`. A program that loads the library with `dlopen` shows it the hook by `-rdynamic`. An export that must not end its host catches the panic itself (`std::panic::catch_panic`).
- *`shared`* asks for its own file name when a program linked against it starts (SONAME), and stays loaded after `dlclose`, since threads and the host may still hold what is in it.
- *`static`* is one object, position-independent, so it goes into an executable or a shared library. It is made with GNU binutils (`ld`, `objcopy`, `ar`). It has nothing of the `--link-lib` libraries: a note names them for the host's own link.
- *Names* that C, C++ or gcc has a use for (`class`, `unix`) get a `_` in the header; an export named so is refused (exit 2): give it another by `link "…"`.
- *`--header`* declares each export with its `///` text, the structs they point to, and the hook, and says what the host promises: what the pointers it passes point at, and that nobody writes there during the call.
- *A value C cannot hold*, a struct with a `Buf` or an enum, C has by a handle where the type is declared `export "C" struct` or `enum` (R-ExportHandle): `struct <name>_<Type> { uint64_t handle; }`, 0 for `None`. The library keeps the value until C hands it to the export that takes it by value. One that has ended, was made up, is another type's, or that another call holds alone, ends in the panic above, naming the export and the parameter.

**CPU features** (systems.md §18.4). The binary detects its CPU's features at start-up (`cpuid` and `xgetbv`; on Intel Macs, also the kernel's AVX-512 capability when ZMM state is lazy; none off x86) and masks them with `WEIR_CPU`, which removes features and never adds one; a name that is no feature exits 2 before the program starts, with the interpreter's message. `Cpu.avx2()` and its kind read that set, and `with t = HasAvx2[cpu]()` halts `the CPU lacks `Avx2`` (exit 9, `outcome: halt …` under `WEIR_RT=--report`) where it lacks the feature.
On x86, every function instance given a feature capability, directly or held by a handler instance it is given, is compiled with that feature (LLVM `"target-features"`, after the build's `--target-feature`s); while a program has one, every vector argument and result crosses a call in memory, since LLVM passes vectors in the registers each function's own features choose. A build whose target has a feature (`--target-cpu x86-64-v3` has `Sse42`, `Avx2` and `Bmi2`) answers its query `true` and tests nothing at its installation: such a binary requires the feature, whatever `WEIR_CPU` says.

Exit: 0, 1 diagnostics, 2 outside the native slice, 7 clang or I/O (an unusable scratch or cache directory).
Exit 2 prints one line on stderr, `outside the native slice: <what> at <file>:<line>:<col>`, then `, in <unit> at <file>:<line>:<col>` for each function instance, handler clause or drop glue being lowered, innermost first down to `main`: a drop glue's place is the destruction that runs it, a function's its declaration (the first eight and the outermost; a longer chain names how many it skips). A refusal met after lowering (a frame's or callback's) names no place, but for one: `main` as a function that would suspend, which nothing resumes.
That one says what it would suspend at, a `with` that passes on a suspension of its body because a closure its body names may suspend (as one calling a recursion still being compiled may), and what to write instead: call the closure outside the `with`'s body. Then `, in <unit> at <file>:<line>:<col>` for each function, clause or `with` body from that place down to `main`, each place the one on the way: the `with` or the call of the next function.
A program needing infinitely many native instances is outside the slice: a recursion that calls itself under a suspending handler it installs (an instance per installation; a handler whose clauses all run in place, core.md §1.3, is not one), or a forwarding one (`with down: E`, whose instance names the one below it), makes a new instance per level, and `weir build` stops at the 129th instance of one function or clause nested in its own, naming it and the latest instance, exit 2 (the checker refuses growing type arguments, W-Type clause 13).
7 also, with one line on stderr and nothing compiled, when the compiler is not LLVM's clang 23.1 or newer (a `23.0.0git` trunk build is refused, as is Apple's clang by name) or the host is neither Linux nor macOS on x86_64 or arm64.

Every function is emitted with stack probes, and the runtime turns a fault in a thread's stack guard into `halt "stack overflow"` on stderr and exit 9.
Unlike other halts it prints no outcome line under `WEIR_RT=--report` and loses what stdout still buffers; a `--tsan` build installs no such handler.
On Linux the main thread's guard is found at its first fault, from `/proc/self/maps`, else (no free descriptor, no `/proc`) from its stack's end and `ulimit -s`: with an unlimited stack and no `/proc` that fault is a plain SIGSEGV.
On macOS the runtime reads each thread's stack bounds from pthreads before running Weir code on it.
A recursion's frames are on the machine stack unless it may suspend: one whose only performs are of ops whose clauses resume in tail position (core.md §1.3) is a plain recursion, so its `-O0` binary halts `stack overflow` some 100,000 calls deep, as a recursion with no perform does (the interpreter ends one that deep `inconclusive (depth limit exhausted)`); `-O` often makes it a loop, and a larger `ulimit -s` gives it room.
A native binary writes what it printed before it waits (for a connection, a timer, a lock another thread holds, a line of standard input) and when it ends, so `./server | tee log` shows `listening` at once and a prompt is seen before its answer is read; between two waits stdout is buffered as C's is (glibc stdio's blocks, 4096-byte writes into a pipe), so a loop that only computes and prints is written a buffer at a time.

```sh
weir build -O examples/wc.weir -o wc && ./wc README.md
```

Runtime objects are cached in `$XDG_CACHE_HOME/weir` (else `~/.cache/weir`, else `$TMPDIR/weir-<uid>`); scratch files go in `$TMPDIR`. Large `-O` builds also cache the program's objects there, compiling missing units in parallel within the process's CPU affinity. A change to an imported inline body invalidates its callers' units too. `-g`, `--tsan` and `--remarks` keep one module, as does `--emit-llvm`. `par` runs on OS threads (`WEIR_RT=--sequential-par` for the deterministic schedule).

**macOS** (experimental): select LLVM's clang from conda-forge on Intel or Homebrew on Apple Silicon (README.md “macOS”). An Intel `weir` builds x86_64 executables, even under Rosetta; an Apple Silicon `weir` builds arm64 executables. The SDK comes from `SDKROOT` or `xcrun --sdk macosx --show-sdk-path`; the deployment target defaults to 13.0. With `-g`, look for the line tables in `<output>.dSYM` beside the executable.

On macOS `--confine` is refused, not ignored. The host has no Linux read leases: `Dir::map` of a regular file returns `OperationNotSupported`; use `Dir::open`. Simulated mappings are unchanged.

**The binary** is a plain program.
It reads stdin through the root's `Stdin`, writes to stdout only what the program writes to `Stdout`, and writes the root `Stderr` to fd 2.
It exits 0 for a value, `n` for `exit <n>`, 9 for a halt or an unwind (naming it on stderr: `halt "message"`, a panic's with ` at line:col` after it, in every build, `-g` or not) and 4 when the machine ended the run (a deadlock, a memory or threads limit).
A failed write to stdout or stderr is kept until the program's next `try_write` (`std::io`'s `StdoutWrite` and `StderrWrite`) answers it, the stream writing nothing meanwhile; a `print` that meets or finds a pipe nobody reads ends the process by SIGPIPE, a shell reporting 141, while device pipes and sockets answer `EPIPE` (decision 556).
A process started with SIGPIPE ignored (`trap '' PIPE`, a supervisor) is not ended so: a pipe nobody reads is then a failure like any other, as C's tools and Go's runtime treat it, and `weir run` alike (decision 14697).
A failure no `try_write` answered ends a run that would exit 0 by SIGPIPE for a closed pipe, else as `halt "standard output: <error>"` (`standard error`), exit 9; a run ending otherwise keeps its status, and the runtime's own lines on a failing stderr are dropped (decision 14690).
Two limits: a print loop into a device that keeps failing (a full disk, a closed pipe with SIGPIPE ignored) keeps running with its writes dropped until it ends, then exits 9; and a program started with fd 1 or 2 closed may have that descriptor taken by the next file it opens.
A halt (the root `Process.abort`, a dynamic check's halt, out of memory) waits for no other thread: it writes what stdout buffers only when no other thread is printing, then its line in one write to fd 2, then `_exit`s, running no `atexit` handler; so it ends even while another thread is blocked writing, whose buffered output is lost as C's `abort` loses it (the root `Process`'s row is `{halt}`, which `realtime` admits; decision 5720).
On a real backend `op_getrandom` draws from the operating system (`getrandom` on Linux).

Every argument is the program's, `--` and `--report` included: `./prog ARGS` sees what `weir run f.weir -- ARGS` sees. The runtime's own flags come only from the environment variable `WEIR_RT`, e.g. `WEIR_RT='--report --dir /tmp:data' ./prog args`:

| `WEIR_RT` flag | Effect |
|---|---|
| `--report` | print the outcome and trace after the output, as `weir run` does, the root `Stderr` in the trace; then, where the system refused threads, for how many branches of a `par`: `threads refused: 3` (R-Par clause 12). The first refusal is a line on standard error with or without it |
| `--coins x`, `--coins-file x` | replay a path `weir explore` printed. A `p` item is refused, exit 2: ``weir: `--coins` item `p0` pauses a world's task after an atomic operation, which only the interpreter replays (`weir run --coins`): natively a task runs on between its suspensions``; so is a `w` item: ``weir: `--coins` item `w0` is a weak-memory choice, which store an atomic load reads or where a store goes, which only the interpreter replays (`weir run --coins`): natively the hardware makes it`` |
| `--dir path[:name]` | as `weir run --dir`, on a real backend, exiting 2 likewise; under `WEIR_DEVICE=sim` it is set aside |
| `--sequential-par` | run `par` on the deterministic schedule |
| `--alloc-count-file x` | write `<allocations> <live root-heap blocks>` to `x` at exit; with it or `--report` a halt ends as the other outcomes do, under the runtime's lock and through `exit` |
| `--stress-drain-us n` | test-only, real backend: each pump of a device worker pauses `n` microseconds (0 to 1000000, else exit 2) between issuing the cancels other threads queued and applying the completions it reaped, widening the window where a cancel is queued for an op that has already completed (decision 11700) |
| `--stress-threads n` | test-only: the threads of `par` branches are at most `n` (0 to 256, else exit 2) at once, and one more is refused as by the system's limit (decision 17270) |

Without `--report` a native binary prints only what the program writes, no outcome line, so a script that reads a native run's outcome sets `WEIR_RT=--report`.

A flag's operand runs to the next word starting with `--`, so `--coins true, false` is one operand; an unknown flag in `WEIR_RT` exits 2.

Two binaries read none of `WEIR_RT`, `WEIR_DEVICE` and `WEIR_CPU`: one whose package's `weir.pkg` says `runtime sealed` (syntax.md "Packages"), and one started with more rights than its starter's (set-user-ID, set-group-ID or file capabilities: `AT_SECURE` on Linux, `issetugid` on macOS).

**`--confine`** (systems.md §26, research/confine.md). The build computes the program's root authority from the device ops its lowering reaches and prints it, `note: --confine: the program holds files; refused: network, process creation, io_uring, metadata writes`. Before `main`'s body the binary sets `PR_SET_NO_NEW_PRIVS`, a Landlock domain and a seccomp filter, on every thread; refused calls fail as errors (`EPERM` from seccomp, `EACCES` from Landlock), to Weir code, `unsafe` code and linked C alike.
A look-up of a host's name, `op_resolve`, answers for an address as text and for `localhost`.
For any other name it is `ENOSYS`: the system's tables are outside what the program was handed.
Network held: sockets as unconfined; not held: `socket`, `bind`, `listen`, `connect`, `accept` refused, and TCP bind and connect by Landlock where its ABI has them (4).
Files held: only beneath the working directory, the `--dir` preopens and the directories its arguments' paths lie in (a binary started at `/`, or given `/x`, reaches everything), which needs Landlock ABI 2 (Linux 5.19); not held: every call that opens or creates by path refused.
Always refused: `execve`, `fork` and other process creation (threads stay allowed), `ptrace`, io_uring, and changes of modes, owners, times, extended attributes, mounts or the working directory. A confined binary runs on epoll, since a ring's operations bypass seccomp; under `WEIR_DEVICE=uring` it halts at start.
Not confined: threads, clocks, entropy, the standard streams and every inherited descriptor, `stat`-like reads of any path, memory calls. A kernel lacking a mechanism the program needs (seccomp filters; Landlock ABI 2 for a program holding files) halts the binary at start, `halt "--confine: …"`, exit 9. Without `--confine` nothing is linked or called.
Not reviewed: `--confine` has had no adversarial review (the round's review stream was refused by its model provider's safeguards and was not rerouted), so it is defence in depth, not yet a reviewed security boundary;
untested doors named for a reviewer: the x32 system call ABI and 32-bit entry on x86_64, descriptors inherited at start, `open_by_handle_at`, threads made by raw `clone`, and code that runs before the runtime confines (C constructors of a linked library).

### weir bind

```text
usage: weir bind [-I <dir>].. [-D <name>[=<value>]].. ([--row <atom>,..] [--sym <name>,..] [--const <name>,..] | --check <file.w|file.weir>) [--format human|short] <header>..
```

Reads C function declarations and integer constants from the headers through clang's JSON AST (`clang -x c -fsyntax-only -Xclang -ast-dump=json`, the clang `weir build` runs, with each header as `#include <h>` and the `-I` and `-D` options given) and either writes them as Core W (the raw layer) or checks a program's linked externs against them (research/ffi.md §4.4).

| Option | Effect |
|---|---|
| `-I <dir>` | a directory clang searches for headers; repeatable |
| `-D <name>[=<value>]` | a macro clang defines; repeatable |
| `--row <atom>,..` | each `--sym` declaration is an authority extern with this row and no block (W-Link clause 2); once, and only with `--sym` |
| `--sym <name>,..` | the raw layer: each symbol's declaration, in order; repeatable |
| `--const <name>,..` | each integer macro or enumerator as a `const`, in order; each name a C identifier; repeatable |
| `--check <file.w\|file.weir>` | each linked extern of the file's own modules against the headers, by ABI class; excludes the three above |

**`--sym`** and **`--const`** print a comment line naming the command (`// weir bind --sym strnlen string.h: raw layer, …`, so a committed file says how to regenerate it), then each constant's `const`, then per symbol one Core W declaration in ABI-plain types.
Without `--row` a declaration is pure, `with {}`, with the stub model `loop {}`, which checks and ends an interpreted path inconclusive (research/ffi.md §7): replace it with the model and refine each type by its ABI class.
With `--row`, it declares that row and has no block, since a foreign effect's `model` handler is its model and only a `link` handler calls it (research/foreign-effects.md).

```text
const SQLITE_OK: i32 = 0;
extern "C" fn strnlen(string: Ptr[foreign] u8, maxlen: usize) -> usize with {} link "strnlen" { loop {} }
extern "C" fn sqlite3_open(filename: Ptr[foreign] u8, ppDb: Ptr[foreign] u8) -> i32 with { block } link "sqlite3_open";
```

An integer is `i8`…`u64` by its width and signedness (LP64), `usize` when its typedefs pass through `size_t` and `isize` through `ssize_t` or `ptrdiff_t`; `_Bool` is `Bool`, `float` and `double` are `f32` and `f64`, a `void` result `Unit`.
A data pointer is `Ptr[foreign] T`, `T` its pointee's integer or float type, else `u8` (`void *`, `char *`, a struct, a pointer: an out-pointer `sqlite3 **` too, which a refinement writes `&mut Ptr[foreign] u8`).
A function pointer is `Ptr[foreign] u8`, its ABI class: the values a program has for it are an address C documents, made by `ptr_from_addr` (SQLite's `SQLITE_STATIC` is 0, `SQLITE_TRANSIENT` the address `-1`), or one C returned; a callback is research/ffi.md §8 step 5's.
Header nullability annotations are not read: a refinement writes `Option` where C accepts or returns null.
A parameter is named as the header names it without leading underscores, `a<i>` when unnamed; a Core W keyword or a repeated name gets a `_` suffix.
A symbol that does not map prints nothing on stdout and ``weir: bind: `<sym>`: <why>`` on stderr: absent from the headers, a variable, `static`, variadic, a block pointer, a struct or union by value, a plain `char` (its signedness is the target's, so a refinement picks `i8` or `u8`), a `long double`.

A constant is evaluated by clang: each name is the initialiser of a probe enumerator (`enum { … = (NAME) };`), so it maps when C reads it as an integer constant expression, a macro or an enumerator, and the `const`'s type is the expression's C type mapped as above (`int` is `i32`, an `unsigned long` macro `u64`, a `size_t` one `usize`).
A negative value is written `0 -% m`.
A name that is not an integer constant (a string or pointer macro such as `SQLITE_VERSION` or `SQLITE_STATIC`, a function-like macro, an undeclared name, a Core W keyword) prints nothing on stdout and ``weir: bind: `<name>`: is not an integer constant: <clang's error>`` (or why its type does not map) on stderr.

**`--check`** reads the file as `weir elaborate` does, without checking it, and prints a line per linked extern, pure or with authority, in order: ``<path>:<line>:<col>: `<name>` links `<sym>`: <sig>: ok``, or ``…: declared <sig>, the header <sig>``, ``…: the headers declare no `<sym>` ``, or why one side does not map.
A signature is written by ABI class, `(i32, ptr, u64) -> void`: `Int`, `isize` and `i64` are `i64`, `usize` `u64`, `Bool` `u8`; `Str`, `&T`, `&mut T`, `Ptr[r] T` and `Option` of a borrow or pointer are `ptr`, as a header's function pointer is; `&Slice T` and `&mut Slice T` are two, `ptr` then its length `u64`.
A pointer's pointee is not compared.

Exit: 0; 1 when a symbol or constant does not map or an extern does not match (what maps is still printed); 2 for a usage error or a file that cannot be read, parsed or elaborated; 7 when clang fails (a header not found), its first lines of stderr printed.

```sh
weir bind --sym strnlen,memchr string.h > raw.w
weir bind --row block --sym sqlite3_open,sqlite3_close --const SQLITE_OK,SQLITE_ROW sqlite3.h
weir bind --check app.weir unistd.h string.h
```

### weir fmt

```text
usage: weir fmt [--check | --write] [--format human|short] <file.weir|dir>..
```

Prints one surface file in the canonical layout on stdout (docs/surface.md §14).
A directory, or more than one path, needs `--check` or `--write` (a usage error otherwise).
A directory stands for every `.weir` file beneath it, in path order: a hidden directory and `target` are left out, a `.w` file is passed over, and no symlink is followed, so nothing outside the directory is read or rewritten.
Every file is formatted whatever an earlier one did.

| Option | Effect |
|---|---|
| `--check` | exit 6 when a file is not canonical, printing each such file against its canonical layout as a unified diff on stdout (`--- file`, `+++ file (formatted)`, `@@ -l,n +l,n @@` hunks, 3 context lines) and `<file>: not formatted` on stderr |
| `--write` | replace each file that is not canonical, whole or not at all: a file beside it is renamed over it, through a symlink named on the command line, permissions kept; prints `wrote <file>` for each file it replaced; exit 2 when it cannot |

Exit, the first that applies to any file: 2 a path that cannot be read or written, or a `.w` file named on the command line; 1 `S-Parse`; 6 `--check` and not canonical; else 0.

```sh
weir fmt --check examples/tour.weir
weir fmt --check .
weir fmt --write examples std/buf.weir
```

### weir elaborate

```text
usage: weir elaborate [--reached] [--format human|short|json] <file.w|file.weir>
```

Prints the Core W a surface program elaborates to (a `.w` program is printed back), its warnings and errors on stderr in the `human` or `short` layout. `--format json` prints the elaboration's diagnostics as `weir check --format json` does, and no Core W.

The program is printed as `weir check` judges it: every item of its own files, since each is checked whether or not anything calls it, and the std items they reach.
The prelude's items (`Option`, `Alloc`, …) are never printed: another reader of the text needs src/prelude.rs's too.
`--reached` prints only the items `main` reaches by name, still a program on its own: an item, an enum by a variant's name, an `impl` once its trait and its type are reached, and a `link` or `model` handler once its effect is.
It takes a word for a name wherever it stands, so it prints more than runs; `weir build --instances` lists what a build compiles.
A file with no `main` (a library, a std module) elaborates too and is printed whole, so two binaries' output over std compares byte for byte; `--reached` refuses one (exit 2).

Exit: 0, 1 with `S-` diagnostics, 2 for `--reached` with no `main`.

```sh
weir elaborate examples/tour.weir
weir elaborate --reached examples/wc.weir
```

### weir query

```text
usage: weir query type|row|envelope|summary|interface|residual|callers
                  <item|line:col> [--format human|short] <file.w|file.weir>
```

Prints one fact of the check about an item or a position; its one option is the layout of the diagnostics of a program it refuses. It answers of what the program reaches: a function's `callers` are the program's own calls of it, and an item of std that nothing here reaches is no item.

Exit: 0, 1 diagnostics, 2 an unknown target.

```sh
weir query summary main examples/tour.weir
```

### weir interface

```text
usage: weir interface [--check <file.iface> | --diff <base> | --since <rev>
                      | --blame <item> | --bless [--lib]] [--format human|short] <file.w|file.weir>
```

Prints every user item's interface: bounds, summary facts, envelopes, a handler's answer and resume, and `with` facts. Any file reads as a library (no `main` needed; `--lib` goes with `--bless` alone).

| Option | Effect |
|---|---|
| `--check <file.iface>` | print `ok` when every `pub` item's interface is the committed one or below it (narrowable entries listed after `ok`); else malformed lines and a per-item diff in Core W names, as the file records them, exit 6 |
| `--diff <base>` | class each item against `<base>`, another version of the file, and say whether the change is breaking, additive or internal (below); exit 6 when it is breaking. A `pub fn` that starts using a capability it declared `reserve` is `Same`: its entry already carried the facts (R-UnusedCap clause 6) |
| `--since <rev>` | `--diff` against the file as revision `<rev>` of its git repository has it (a branch, a tag, `HEAD~3`, a commit id) |
| `--blame <item>` | the newest commit that moved the interface of `<item>` (a path as `weir query` takes it), and how it moved (below) |
| `--bless` | rewrite the `.iface` of each program file in the file's own package (the nearest `weir.pkg`), printing `wrote <path>` or `<path> is current` per file. One run writes what the package's bodies say, whatever the files it replaces hold, so a second is always `is current` |
| `--bless --lib` | rewrite the file's own `.iface` alone, from its bodies and the committed entries of what it imports ("One module" above), in about a second whatever the package's size: the bytes `--bless` writes for it once its imports are current. An import whose entries are stale refuses it, exit 1, naming the `--bless --lib` to run first; one that imports the file in turn could not be first either, so it is blessed with it |

Exit: 0, 1 diagnostics (of the file, or of the version it is compared with), 2 an unreadable `.iface` or base, a file in no git repository, a revision or item that names nothing, no package above the file (`--bless`) or a dependency's interface that is not current (`--bless`), 6 the interface differs (`--check`) or the change is breaking (`--diff`, `--since`), 7 git or the cache fails.

```sh
weir interface --bless std/buf.weir
```

A blessed `.iface` holds a `#` header saying what the file is, how to regenerate it and to review its diff on upgrade, then the `pub` entries, or a line saying the module commits nothing; a module with nothing to commit gets no file unless it has one.
Among them, without `pub`, is the row of each drop glue, handler, impl and abort consumer the `pub` items reach that has one (core.md R-Interface): its header, what it performs with no capability and the type a `pub` handler answers where a package declares it. Another package's `.iface` (a path or git dependency's) is never written: one that is not current refuses the blessing, writing nothing, and names the `weir interface --bless <its file>` to run.

std's `.iface` files and std's own source are embedded in the `weir` binary, so after a std edit a `weir` built before it blesses from the old source and checks against the old interface: rebuild, bless, rebuild, then test.
`--bless` of one std module writes the `.iface` of that module and of every std module its load reaches (those it `use`s, directly or through others), each printed `wrote <path>` or `<path> is current`, and refuses, writing nothing, only on a diagnostic other than R-Interface: after a change spanning std modules that do not load one another, bless each changed module in turn; the first R-EnsureFact in any module loaded blocks it.
A program loads std modules by the names it writes, so `weir check --lib` of a std module sees methods that a program naming other modules does not.
`weir interface --check <file.iface> <module>` of a std module lists every `pub` item of each other std module its load reads, the prelude's among them, as added (exit 6): those are files of the program when std is read from disk, and the file holds one module's. To see whether a std interface moved, run `--bless` and read `git status`.
A function's entry and result facts are those it declares (`requires`, `ensures`), private or `pub`: `weir interface` prints them in the signature, and `--check` compares `pub` items only.

**`--since <rev>` and `--diff <base>`** say what a change lets code do without anyone reading a body. Both programs are loaded whole and must check. Each item that differs is one line, `class header`, worst for a caller first, then a count, then, for a surface program, the change's compatibility:

```sh
weir interface --since main tests/cli/interface.w
```

```text
widened   pub fn twice[l: Lg](f: fn() -> Unit) -> Unit
  - callback f: envelope edges {A, S}
  + callback f: envelope edges {A, S}; pinned: l not portable
body      pub fn fill<r: region>(a: &mut Arena[r]) -> Int
2 items differ from main
```

| Class | The item | Compatibility, for an item callers were checked against |
|---|---|---|
| `removed` | is in the base only, or only the base writes it `pub` | breaking: a caller names an item that is gone or hidden |
| `signature` | has another header (parameters, capabilities, types, a `const`'s value, or a `pub const fn` that lost its `const`); `was` is the base's | breaking: a call was typed against the base's header |
| `changed` | has other interface lines that are in no order with the base's: a bound, a handler's or a drop glue's facts | breaking: nothing shows that a caller still checks |
| `widened` | is above the base in R-Interface's order: a caller checked against the base may no longer check | breaking |
| `ceiling` | is new to callers, a `drop` glue or a handler as well as a `pub fn`, and names an effect or atom that nothing they could run of the base names (R-Ceiling clause 2) | breaking: a dependent whose `dep` line has a ceiling is R-Ceiling at it, run or not, until its manifest admits the effect |
| `blanket` | is a new `canon` (an `impl`) at none of the program's own types, of a trait dependents could implement | breaking: a dependent's own `impl` of the trait may now overlap it (S-Coherence) |
| `grant` | is the manifest, `weir.pkg`, granting `unsafe` to a module where the base's granted none | breaking: every dependent's `dep` line must end in `unsafe` (R-UnsafeDep) |
| `narrowed` | is below the base: every caller still checks, a function newly `pub const fn` among them | additive: only a function narrows, and code implements an effect's operations, never a function |
| `added` | is in the current program only, or only the current one writes it `pub` | additive |
| `decl` | is a `struct`, `enum`, `effect`, `bound`, `extern` or `canon` whose canonical text differs, or a struct whose fields written `pub` differ | breaking |
| `manifest` | is the manifest with other lines, none a first `unsafe` grant | internal: `unsafe` acceptance and ceilings are per `dep` line, of the dependencies it names |
| `body` | has the same interface over another body, compared as canonical Core W, so layout and comments are no difference | internal to every call, which is checked against the interface alone; a dependent's `const` that evaluates the function sees the new body (below) |

`- ` lines are interface lines only the base has, `+ ` lines those only the current program has; names read as `weir interface` prints them.
When the file is in a package and so is the base, the comparison is of the package: every module under its root (as `weir doc <dir>` loads them) and its `weir.pkg`, in both versions.
The last line is the package's compatibility, `compatibility of package `<name>`: …`, or for a file in no package the file's, `compatibility of file `<path>`: …`: the worst of its items', the number of items that make it so and the first three of them, and the release it means under semantic versioning.
A breaking change is a minor release before 1.0 and a major one from 1.0, an additive one a patch release before 1.0 and a minor one from 1.0, an internal one a patch release.
After the release come what a dependent's ceiling must newly admit (`ceiling` items), and `a dependent's `const` evaluating `f` runs its new body`.
That clause names each `pub const fn` of both versions, and each `canon` declaration (an impl), handler and struct's drop glue (`drop S`) code outside the package uses, with the same interface, whose run reaches an item whose text differs.
The run's reach is the check's (callees, `const`s, the impls of each trait named, drop glue): only a `const fn`, an impl, a handler and drop glue run in another package's `const` (core.md R-Comptime clauses 8, 10).
A `const` initialiser runs at compile time any function whose capability parameters are all of `Alloc`, `Free` or `Panic` (R-Comptime clause 1), so such a dependent's value, or its check, may change though no interface did.
Callers outside a module are checked against its `pub` items only, so the move of an item that is not `pub` is internal whatever its class.
A type, effect, limit, `extern`, handler or drop glue counts when the surface program writes it `pub` (a named `impl` counts as its trait does), or a `pub` item's interface names it, directly or through the text of another item so counted; each version is read on its own.
A `canon` counts when one of the program's own types it is at counts, or, at none of them, when its effect does.
A Core W (`.w`) file writes `pub` on functions and constants only and no program imports it: it gets no compatibility line, and exit 6 still says a `pub` item may break a caller.
A breaking change is exit 6; an additive or internal one exit 0.
Std's own items are not compared.

`--since` reads the revision from the repository the file is in: it clones that commit into the cache `weir fetch` uses (`git/<commit>`, read-only, kept), so a second comparison with it clones nothing, and nothing is fetched from anywhere else.
A `path` dependency outside the repository is not in that tree.
`--diff <base>` takes the other version as a file instead, for a tree you already have: `weir interface --diff ../base/examples/echo.weir examples/echo.weir`.

**`--blame <item>`** answers "which commit let this function do that". It walks the commits that changed a file the program loads today, newest first, checking each revision as `--since` reads it, and stops at the first whose version of the item has another interface: the commit after it moved the item, and is printed under how.

```sh
weir interface --blame twice tests/cli/interface.w
```

```text
widened   pub fn twice[l: Lg](f: fn() -> Unit) -> Unit
  - callback f: envelope edges {A, S}
  + callback f: envelope edges {A, S}; pinned: l not portable
in 5f0f097 2026-11-01 Ada: twice logs after the callback
```

A commit that edits only bodies, or other files, is passed over. An item no commit moved is `added` by the oldest one read; an interface that differs from the newest commit's ends `in the working tree, not committed`. A revision this `weir` rejects ends the walk with exit 1 and the newest state known to have the interface. Each revision read is one cached tree and one check of the program.

### weir doc

```text
usage: weir doc <name>
       weir doc --search <word>..
       weir doc [--out <dir>] [--format human|short] [--std | <file.weir> | <dir>]
```

With a name or words, looks one thing up in what the binary embeds, std and the guides ("Looking up" below). Otherwise writes the API reference (docs/surface.md §15) of a file's module, of every module of the package at or above `<dir>` (default `.`), or of the embedded std. It elaborates and never checks.

| Option | Effect |
|---|---|
| `<name>` | print one module, item or method of std, the sections of a guide, or one section |
| `--search <word>..` | print the names of the std items and guide sections the words are about; takes no other option |
| `--out <dir>` | write `index.md` and `<module>.md` plus static HTML (`.html`, `style.css`, `logo.svg`, `highlight.js`, and the search: `search.js` with its index `search-index.js`) there instead of Markdown on stdout; for a file or a package, std's reference, which its links reach, goes to `<dir>/std/` (`wrote <n> files to dir, and std's reference to dir/std`), and the package's search index holds std's items too |
| `--std` | document the embedded std; takes no file or package |

Exit: 0, 1 diagnostics, 2 no package, an unreadable file, or a name or words nothing answers, 7 `<dir>` unwritable.

```sh
weir doc HashMap::insert
weir doc --std --out target/doc-std
```

**Looking up.** `<name>` is a path of std or its last segments: `std::map` prints a module's doc comment and a line per item, `std::map::HashMap` or `HashMap` a type's declaration, doc comment and each method's signature, `HashMap::insert` one method with its row, doc comment and example. `std` lists the modules.
A name several entries share (`insert`) prints a line for each; where just one of them is an item, not a member, that one is shown and the others are named after it. An unknown name exits 2 naming the nearest.
`reference` and `idioms` list the sections of docs/reference.md and docs/idioms.md, and `reference:3.8` prints one, with a line for each section below it (`idioms:0` is what stands before the first, its table of forms).
`--search` ranks by where a word stands: a name, a path, the doc comment's first paragraph, the rest. It keeps the entries that answer the most of the words, at most 20 items and 8 sections.
An existing file or directory of the name is a package, not a name: write `./map` or `std::map` to say which. A lookup parses std and elaborates nothing, so it shows no `.iface` line; the full reference does.

**The reference.**

Each `pub` item has its declaration as `weir fmt` writes it, its `///` doc comment, its members (ops with their control kinds, methods, `pub` fields, variants, clauses; a struct with other fields shows `/* private fields */`) and a `pub fn`'s committed `.iface` lines.
A `#[builtin]` item, std's declaration of a compiler built-in (surface.md §3), says `Built-in` where a `pub fn` has `.iface` lines; its built-in types head the Types group, with their methods under them: `std::prelude`, `std::sched`, `std::device`, `std::raw` and `std::simd` are made of them.
``[`Name`]`` links resolve as the module's code names them, its imports and std's items included.
A doc comment's ` ```weir no_run ` and ` ```weir error R-X ` blocks render as Weir, like ` ```weir `; `weir test` runs them (doc tests, "weir test").
The HTML pages' search box (`/` or `s` focuses it) takes a name or path (`HashMap::get`), a kind filter (`fn:`, `type:`), a signature (`Str -> String`, `HashMap, K -> Option<V>`), `with <Effect>` (what may perform it) or `for <Effect>` (its handlers); surface.md §15.

### weir fetch

```text
usage: weir fetch [--locked] [--format human|short] [<dir>]
```

For the package at or above `<dir>` (default `.`): walks its dependency graph, clones each `dep … git <url> rev <commit>` with the `git` binary into the cache, hashes each tree and writes `weir.lock`. Prints `fetched|cached <package> <url> rev <commit>` per git package, and `wrote <lockfile>` when it changed. It is the only command that runs git; every other one reads the cache and the lockfile (R-Lock, exit 1).

| Option | Effect |
|---|---|
| `--locked` | refuse a revision the lockfile does not pin before fetching it, and a lockfile the graph would change; write nothing |

Exit: 0; 1 the graph breaks a rule (R-DepCycle, R-DepName, R-DepSource, R-UnsafeDep); 2 no package or an invalid manifest; 6 `--locked` and the lockfile differs; 7 git missing or failing, an untrusted cache, or a tree whose hash is not the one pinned.

```sh
weir fetch --locked
```

The cache is `$WEIR_HOME`, else `$XDG_CACHE_HOME/weir/deps`, else `~/.cache/weir/deps`. A clone is at `git/<commit>`, read-only; the cache is refused unless it is owned by you and not group- or world-writable.

### weir explain

```text
usage: weir explain <rule> | --list
```

Prints the statement of the rule a diagnostic names in `error[…]`, cut from the specification the binary embeds: an `R-` or `W-` rule's sentence, numbered clauses and `Sources:` decisions as docs/core.md states them (Markdown), an `S-` rule's row of docs/surface.md §12. A rule that is a named clause of another (`R-Envelope-Decl`) prints that clause and names the rule it belongs to. It reads no file.

After the statement comes the rule's example, when it has one: a whole surface program that `weir check` rejects with that rule alone, in a ```` ```weir ```` block, then the lines `weir check` prints for it, in a ```` ```text ```` block.
Save the program as `example.weir` and `weir check example.weir` prints exactly those lines.
The examples are docs/rule-examples.md, embedded too: the smallest case of each rule in tests/surface/reject, without the test harness's lines.
A rule no surface program is rejected with alone (a package rule such as `R-DepCycle`, a rule only Core W reports) prints its statement only.

| Option | Effect |
|---|---|
| `--list` | every rule's name and first sentence, in the order the specification states them |

Exit: 0; 2 when no rule has the name.

```sh
weir explain R-AllocNoSuspend
```

````text
R-AllocNoSuspend. If `E ∈ {Alloc, Free}`, then `S ∉ edges(clauserow(H))`.
1. A clause of `H` also reaches no scheduling point and does not migrate the task.
2. So no `Alloc`/`Free` capability migrates or has a scheduling point (R-Bound's default bound).

Sources: decisions 8, 139.

Stated in docs/core.md §3.

Example, saved as `example.weir`:

```weir
// Allocator handler cannot suspend.
handler AsyncPool for Alloc in up with io: Io, up: Alloc { fallible fn alloc(l: Layout) { io.readable(); up.alloc(l) } fn free(p: Mem) { up.free(p) } fn resize(p: &mut Mem, l: Layout) { up.resize(p, l) } }
fn main() with Alloc { with io = LocalExecutor { with p = AsyncPool { () } } }
```

`weir check example.weir` prints:

```text
error[R-AllocNoSuspend]: `Alloc` clause `alloc` may suspend
 --> example.weir:2:91
  |
2 | ...oc(l: Layout) { io.readable(); up.alloc(l) } fn free(p: Mem) { up.free(p) } fn resize(p: &...
  |                    ^^^^^^^^^^^^^
  = every allocation site would become a suspension point
```
````

`weir check --explain <line>` is the other half: what the checker believed at a line of your program.

### weir kernel

```text
usage: weir kernel [--coverage] [--format human|short] <file.w|file.weir>
```

Prints the program as Kernel W JSON for the Lean model (`model/`): every item of the program's own files, and of the std modules it loads only those its own items reach, as `weir check` checks them (decision 2440). The first construct outside the kernel fragment among them ends the export.

| Option | Effect |
|---|---|
| `--coverage` | per function of the file and the modules it loads (not std's), `fn <name> (<file>:<line>): inside`, or `outside` and one line per construct keeping it out: in its own declaration `<what> (<file>:<line>)`, in an item it names, transitively, ``via <kind> `<name>` (<where>): <what> (<where>)``, in no item `program: <what>`; then `inside: <n> of <m> functions`. Prints no JSON. |

Exit: 0; 2 names the construct outside the kernel fragment (without `--coverage`).
The construct is named at its `<file>:<line>`, as `--coverage` names it (`in the prelude` for the prelude's), so one in a reached std module names that module's file.
`new[c] (e)` is outside the fragment while `new[c] S { … }` and a variant literal are inside (`NewInit::Value`), so a Kernel W witness of a box builds a struct or a variant.

```sh
weir kernel tests/corpus/accept/A-abort-guarded.w
weir kernel --coverage examples/tour.weir
```

### weir lsp

```text
usage: weir lsp
```

Serves the language server over stdio for `.w` and `.weir` files. It has no options.

It answers diagnostics, hover (a local or an expression as `name: Type` or its type, spelled as the file writes types;
a function, method or op by its signature and doc comment;
other items by their interface, effects by their declaration;
an attribute by what it does, a module in a `use` by the doc comment that opens its file;
items named as written), completion in `.weir` files (after `e.` the fields and methods of `e`'s type as the check typed it, else as the declarations `e`'s initializer calls give it, nothing when neither does;
those methods are its own, the ones the traits it implements give it, derived and provided ones included, and for a slice, a byte view or an iterator the std functions that are its methods (surface.md §10 "A view's methods"); a string or byte-string literal starts `e` as a local bound to it would;
after `c.` the operations of the effect that capability `c` is of;
after `p::` the modules under `p` and module `p`'s `pub` items, or a type's variants and associated functions, and after `T::` the associated functions and consts its traits give `T`; in a `use` before its first `::` the package's root modules, its dependencies' names and `std`;
where one place takes few names, those: in the braces of a literal or a pattern the fields it does not name yet, after `#[` the attributes the item takes, after `within` the limits, after the `:` of a `struct`, an `enum` or a `handler` what may stand there, after the `=` of `impl Tr for T =` the derives of `Tr`, each with its `use`, after a handler's last `..` the capabilities of its row;
where a pattern starts, in a `match` or after `is`, the variants of what is matched, first;
elsewhere the names in scope, the built-in functions and the keywords, and once a name is begun the `pub` items of modules the file does not import, each with its `use` as an additional edit), definition, references, document highlight, rename, document symbols, formatting, code actions and work-done progress.
In a package, completion reads every module under its root and under each `dep`'s root, whether or not a file imports it, an open file as the editor has it; a module file created or removed outside the editor is seen once the manifest, or a module file not yet seen, is next opened, saved or closed in the editor, and one changed outside it once it is.
A begun name offers at most 100 items that need a `use`, the list then marked incomplete so the editor asks again as the name grows.
Locations in std name a read-only copy in `$XDG_CACHE_HOME/weir`.
References also list the uses that each open document importing the declaring file resolves to the same declaration, whichever file the position is in.
A `.weir` file of a package (a `weir.pkg` at or above its directory) with a `pub` item or a `#[test]` function is diagnosed as `weir check --lib` does, needing no `main`; any other file, a package's binary entry or a file in no package, needs one.
A warning is published with severity 2; one about code that does nothing (the `S-Unused…` rules, surface.md §12) carries the tag `Unnecessary` (1), which an editor fades, and its fix (rename `_x`, delete the import or `mut`) is the preferred quick fix of `textDocument/codeAction`.
A diagnostic's notes and chain are its `relatedInformation`, sent to a client that sets `textDocument.publishDiagnostics.relatedInformation`.
An `S-Cap` reported once for several uses of a capability (surface.md §12) also puts a hint (severity 4) at each of its other uses, naming the capability and the first use's position; on each of those lines `textDocument/codeAction` offers the error's fix, as on its own.

Inlay hints (`textDocument/inlayHint`, `.weir` files) show what elaboration knows that the text does not say: `: T` after a `let` binder written without a type, the type the check gives its initializer (none when the check gives it none),
and `with A, B` where a closure passed for an `Fn` bound would write its row: such a row is never written, and elaboration infers it from what the body performs (surface.md §10, "A closure literal's row"); an empty row shows nothing, and a function's row, always written, gets no hint.
While the buffer does not elaborate, the hints are those of its last text that did, each where the edit since leaves its whole `let` or closure unchanged.
A request for one range supersedes only an earlier one for the same range, so a client's requests for each range it shows are all answered; a client that sets `workspace.inlayHint.refreshSupport` is sent `workspace/inlayHint/refresh` when a module's edit re-checks a document that loads it.
Signature help (`textDocument/signatureHelp`, triggered by `(` and `,`, `.weir` files) shows, inside a call's argument list, the callee's declaration on one line with its `with` row and `requires`, its doc comment, and the parameter the position is at, a handler's state in `with H(` and a tuple struct's fields among them:
the commas of the call's own list before it, never those inside a nested call, a string, a closure's parameters or type arguments; a receiver written before `.` is counted as the first; an argument past the last parameter is at the last. Outside a call the answer is `null`.
The callee is what the name resolves to, a method its receiver's type's; while the buffer does not elaborate, it is resolved in its last text that did, at its place there, or for a call typed since by its name there, a method among those of the type its receiver, a local, has there.

Rename (`textDocument/prepareRename`, `textDocument/rename`) rewrites every occurrence `references` lists of the name at the position: a local, parameter or pattern binding, a function, method, field, struct, enum, variant, type or region parameter, an effect, op, handler or `const`, in `.weir` and `.w` files, and a loop label (its name after the `'`) in `.weir` files.
It reaches every module of the document's package, whichever of them the document is (outside a package: the document and the modules it loads), and answers one `WorkspaceEdit` whose `documentChanges` edit an open document at its version and any other file as it is on disk (version `null`); the client must support `documentChanges`.
A shorthand field `P { a }` becomes `P { a: new }` when the local is renamed and `P { new: a }` when the field is; at the shorthand itself the field is the one renamed.
`prepareRename` answers the identifier's range and the name to edit.

A rename is refused with an error response (-32803) whose message says why: the position names no declaration (a keyword, a literal, a loop label in a `.w` file, a built-in such as `panic`);
the name is declared in std or in a dependency, which are read-only;
a form names it without writing it (a `for` loop is a use of its iterator's `next`);
the program does not elaborate, so not every name in it is resolved;
the new name is no identifier (ASCII letters, digits and `_`, not starting with a digit), is `_`, or holds the reserved `__` in a `.weir` file;
or the renamed program would no longer elaborate or would resolve some occurrence to another declaration.
That last refusal is decided by resolving the renamed program, never by guessing at scopes: a new name is accepted when the declaration keeps exactly its occurrences, so one that shadows a name no occurrence reaches is fine, and one an inner `let` would capture, or that would capture another declaration's uses, is refused with the line.
`prepareRename` gives every refusal that needs no new name.
A package's committed `.iface` is not rewritten: `weir interface --bless` after renaming a `pub fn`.

Exit: 0 after `shutdown`, 1 without, 101 if its request loop panics.

```sh
weir lsp   # started by the editor: see editors/nvim/, editors/vscode/, editors/helix/
```

### Environment variables

| Variable | Read by | Effect |
|---|---|---|
| `WEIR_DEVICE=sim` | `weir run`, `weir explore`, `weir test`, a native binary | the simulated world instead of the host (below) |
| `WEIR_DEVICE=uring`, `epoll` or `kqueue` | a native binary | select a real device explicitly. Linux defaults to io_uring with an epoll fallback; macOS uses kqueue. A backend from another OS is refused. |
| `WEIR_CLANG` | `weir build`, `weir bind`, `weir test --native` | clang executable (default `clang` on `PATH`). Native builds require LLVM 23.1 or newer. |
| `WEIR_BACKEND=own` | the self-hosted `weir build` | above `-O0`, its own optimiser and assembler make the program, whether there is a clang or not, and nothing is said of it (selfhosting.md); unset or empty, clang does where there is one; any other value fails every build with exit 7. `--remarks` and `--tsan` are clang's all the same |
| `SDKROOT` | native builds on macOS | path to the macOS SDK (default: `xcrun`'s). |
| `MACOSX_DEPLOYMENT_TARGET` | native builds on macOS | oldest macOS release targeted, as `major[.minor[.patch]]`. An invalid value or one below 13.0 fails the build with exit 7. |
| `WEIR_CPU` | `weir run`, `weir explore`, `weir test`, a native binary | the features the root's `Cpu` answers present (systems.md §18.4): `all` (the default when unset), `none`, or any of `sse42`, `avx2`, `bmi2`, `avx512` separated by commas, each bringing those it includes (`avx2` brings `sse42`, `avx512` both); read once, so every path of a run takes one branch of a feature test, and a feature handler installed outside the set halts `the CPU lacks `Avx2``; any other name exits 2 before the run; a native binary masks its CPU's with it (`weir build`) |
| `WEIR_RT` | a native binary | the runtime's flags (`weir build`) |
| `WEIR_KEEP_ELIDED=1` | `weir build` | the reference build of the native differential: a `[p]` site whose check the checker's facts entail, which native code computes unchecked (core.md §1.3), keeps its check, and a failure halts `an entailed check failed` at the site instead of panicking; read once. A run of the native suites under it with no such halt shows no record was wrong |
| `WEIR_HOME` | `weir fetch` and every command that reads dependencies | the dependency cache |
| `XDG_CACHE_HOME` | `weir check`, `weir build`, `weir fetch`, `weir lsp`, `weir run`, `weir explore`, `weir test` | the caches' parent (default `~/.cache`) |
| `WEIR_CHECK_CACHE=0` | `weir check`, `weir build`, `weir run`, `weir explore`, `weir test` | reads and keeps no check, IR, object list or test result (below); any other value (`off`) leaves them on; does not disable clang's object reuse |
| `WEIR_CHECK_CACHE=verify` | the self-hosted `weir check`, `weir build`, `weir run`, `weir test` | judges the whole program beside every check that a kept one would answer, and halts `a kept check differs from a whole one` where they are not alike (selfhosting.md) |
| `WEIR_TEST_CACHE=0` | `weir test` | reruns interpreted tests even if a result was kept; the check can still be reused |
| `WEIR_CHECK_THREADS` | every command that checks, `weir lsp` | how many threads a check runs its instance checks on (default: the cpus the process may run on; `1` checks on one). Output is the same at any count: each check a worker ran ahead is kept only where what it read is what the one-thread order reads there, and checked again otherwise; read once |
| `TMPDIR` | `weir build` | scratch files, and the runtime cache when no home is known |
| `WEIR_COMMIT` | the build of weir itself | the commit `weir --version` names |

`weir check` without `--explain` or `--format json`, `weir build`, `weir test` and checked runs and explorations keep a clean check in `$XDG_CACHE_HOME/weir` (`check-<key>`, up to 1,024). The same binary can reuse it without repeating the check. A build can use a run's check, including the types and proofs only native code reads. A check with std headers and a build with std bodies have separate keys. Errors and warnings are not cached.
The key includes the running binary's identity (GNU build id on Linux, Mach-O UUID on macOS), every text and package the load read by name, the load's options and `WEIR_HOME`, `XDG_CACHE_HOME`, `HOME` and `WEIR_SCHEMA_MUTANT`; a torn or stale entry is a miss.
Nothing is kept under `WEIR_CHECK_CACHE=0`, under `WEIR_SCHEMA_REACH` (a mutation pass's recording, whose tests share one cache directory) unless the switch is named (`WEIR_CHECK_CACHE=1`, `WEIR_TEST_CACHE=1`: a test with a directory of its own), by a binary with no build id or UUID, or on Linux by a static `weir` or one started through the dynamic loader (`ld.so ./weir`); a build with debug assertions runs the check on a hit too and stops if the two differ.

After a body edit a check can reuse individual clean function checks, including prelude functions, if the declarations, body and recorded dependencies still agree. A declaration edit can force a full check. The `units-` files hold candidates for up to 512 declaration environments, not verdicts. Removing them loses only reuse.

`weir build --emit-llvm` keeps up to eight IR dumps (`llvm-`). A parallel `-O` build keeps up to 128 ordered lists of its program objects (`link-`), not executables. An unchanged build can skip lowering and emission. It still checks the target, verifies each object and runs the linker, so changing a library or `-o` takes effect. An absent or damaged object means emitting again and compiling only missing units.

The cache also holds compiled objects (up to 4,096, each `.o` with its `.ref`) and the copies of std an editor opens (`std-<hash>`, up to 16). Each kind is bounded by itself: the least recently used go first, checked once every so many files stored (an eighth of the bound; `stored-<kind>` counts them), so a full cache costs a command no more than an empty one. An object used in the last hour, or a std copy used in the last day, stays past the bound. What is unused for 30 days is removed too. Deleting the directory is always safe between commands.

Both entries include Weir's build notes and distinguish options such as `--instances`, `--confine`, claims and `WEIR_KEEP_ELIDED`. `-g`, `--remarks`, `--manifest` and `--cost-report` ask for a fresh lowering. A unit that produced clang warnings is not reused. `--emit-llvm` needs no clang and never uses a target's object list.

Plain `weir test` can reuse a deterministic interpreted test of an accepted program. A pass is keyed by the code the test can reach, the execution limits, choices and host inputs. A failure needs the same whole source load too, so moving a line refreshes the report. Tests with access to host files or foreign models run again. `--native` and `--explore` never reuse test outcomes. `WEIR_CHECK_CACHE=0` disables both check and test reuse.

Under `WEIR_DEVICE=sim` a run has an empty in-memory file tree, no environment variables, no preopened directory (`--dir` is set aside), an input at its end, and `op_getrandom`'s fixed stream instead of the host's entropy.
The program's arguments reach it as on the host (`weir run file -- a b`, `./bin a b`): input the run was given, as deterministic as its source.
It is the world of a native binary under `WEIR_DEVICE=sim`, of the playground, and of the corpus, surface, std and examples test harnesses (the library's default world).

## For maintainers

Everything below is for work on this repository; CONTRIBUTING.md "Test tiers" says when each tier runs, and fuzz/README.md how to run AFL campaigns. The CI and release workflows: `.github/workflows/`. In this half `weir` = `cargo run -q --`.

### Where the commands are written

The commands are written once, in `weir::cli` (`src/cli.rs`: `Command`, `run`), and their exit codes in `weir::exit` (`src/exit.rs`: `Exit`); `src/main.rs` only parses the arguments, and the playground and tests/examples.rs print what `cli::run` prints.
A new option is a field of its `Command` variant, one arm of `parse_args`, and its command's row of `COMMANDS` in `src/main.rs`: the usage and the option's line.
That table is the one source of `weir --help`, each command's help and the usage a usage error quotes; tests/cli.rs `docs_repeat_each_usage` fails until the synopsis above repeats it.
A command that loads no one program (`fetch`, `doc`, `explain`, `fmt` over paths, `bind`, whose C side is `src/bind.rs`) is a `cli` function of its own, which `main.rs` calls from its own `Invocation`.

Decisions behind the behaviour above, by number in docs/decisions.md and its older parts docs/decisions/: the native binary's streams and exit codes 4210–4212, its halt 5720, its panic position 4441, bounds-check values 4442, `WEIR_RT` 4503, `--alloc-count-file` 4581;
root `Stdout` 4030, `Stdin` 4502;
`WEIR_DEVICE=sim` 4186;
choice paths 4520, pauses 4592, `unfreed` 4752;
`--explain-path` 4311, its disk lines 4525;
explore's overlay 4179, `weir test`'s 4181, budgets 4215 and 4312, `--stop-on-failure` 4002, 4006 and 4310, sleep sets off by default 403 and 890;
`weir test` runs only its own package 4490;
`--bless` 4213 and 4494;
`-O` loop alignment 4400;
exit 9 4211.

### Gates and recipes

| Recipe | What it does |
|---|---|
| `just quick [pat…]` | edit loop ([below](#just-quick)) |
| `just handoff [base]` | a stream's hand-off gate from one command, no mutation pass ([below](#just-handoff)) |
| `just check` | merge-batch gate ([below](#just-check)) |
| `just land <branch>` | the integrator's merge of one branch, no mutation pass or fuzzer (docs/agent/rules.md 10, decision 7600; [below](#just-land)) |
| `just background [jobs]`, `just background-report` | the mutation pass and the long sweeps and fuzzers on master, at idle priority in a worktree of their own, written to a report; no landing waits for it ([below](#just-background)) |
| `just landed [--clean] [--idle <hours>]` | the branches and worktrees of what has landed, and their `gate/` and `bless/` branches on GitHub: what would go, and what stays and why; `--clean` removes it, as `just land` does at its end ([below](#just-landed)) |
| `just linearize [--dry-run] [upstream]` | in the checkout on master, before a push: rewrites master since `upstream` (default `origin/master`) as one plain commit per commit of its first-parent line, a landing's merge replaced by a commit with exactly its files and its branch's message and author (several commits' messages oldest first), so nothing is gated again; refuses off master, with uncommitted changes, an `upstream` not an ancestor, or an octopus merge; moves `refs/weir/mutated` along (decision 14003; scripts/linearize_test.sh) |
| `just deep <base> [seed]` | the long gate `just background` runs on master, off the critical path ([below](#just-deep)) |
| `just mutants-owed [base] [jobs] [flags]` | the mutants src/ has that it did not have, or excluded, at `refs/weir/mutated` (the last pass's HEAD, shared by worktrees) or `base` if newer, through `just weir-mutants --since` (by key, so moved code owes nothing; [below](#just-weir-mutants)); moves the ref to HEAD unless the driver failed to run (exit 1, 4); survivors, timeouts and deferred mutants to mutants.land/<from>-<to>.txt, marked `(rerun after a timeout)`, `(missed on a sample)` or `(deferred behind a survivor of its function)`, and exit 1; first refuses a `TMPDIR` on tmpfs |
| `just mutants-diff [base] [jobs] [--iterate]` | the mutants the working tree's src/ has that base did not, through `just weir-mutants --since` (timeouts rerun once at a quarter of the jobs, [below](#just-weir-mutants)); `--iterate` reruns only what the last run did not catch, by key, so an edit above a mutant does not rerun it; `--re <regex>` (repeatable) narrows to mutants whose names match; first refuses a `TMPDIR` on tmpfs. It reads no `model/` file: the model's pass is `just model-mutants` |
| `just mutants [jobs]` | every mutant (~20000 by `cargo mutants --list`; put TMPDIR on disk, or it is refused first; `just weir-mutants --iterate` resumes) |
| `just weir-mutants [flags]` | the mutation driver (mutants/, decision 6101; [below](#just-weir-mutants)) |
| `just self-mutants [jobs] [check\|interp] [--all]` | the mutants of the checker written in Weir and of the interpreter that monitors it, those of the functions that changed since the last pass; exit 1 where one survives that no earlier pass knew ([below](#just-self-mutants)) |
| `just matrices [--gate] [name…]` | the route matrices (`tests/matrices/list.txt`; `scripts/matrices.py oracle`; [below](#just-matrices)) |
| `just matrices-diff <base> <new> [name…]` | both binaries check every matrix program, the new one's monitors run wherever either accepts ([below](#just-matrices-diff)) |
| `just rule19-test` | the tests of the agent-tool extensions in the maintainers' records (decision 7903; [below](#just-rule19-test)) |
| `just harness lint\|rules\|owed <base>` | the doc harness (docs/agent/loop.md "Checks"); `lint` also holds docs/commands.md and docs/debugging.md to 600 characters a line, and `scripts/harness_test.sh` (in `quick` and `check`) shows it refusing one a character over; `lint` runs `scripts/guarantees.py --check` (next row) on docs/guarantees.md |
| `just harness host [--gate]` | the worktree count and, on btrfs, metadata used of total (rule 25); `--gate` exits 1 above 95 percent naming rule 25, `git worktree list` and `git worktree remove <path>`; off btrfs or without the `btrfs` tool it says it skipped and passes |
| `just harness cores <n> [--skip <cpu-list>]` | `taskset -c` lists of n whole physical cores each, from `lscpu -e=CPU,CORE`, leaving out every core a skipped cpu belongs to (rule 45) |
| `just harness cores --check <cpu-list>` | exits 1 naming each physical core the list holds only part of (rule 45) |
| `just harness cores --take <name> <n> --ledger <file>` | prints `taskset -c` for n whole physical cores no holder of the ledger has and records them for `<name>`; exits 1 when `<name>` already holds some or too few are free (rule 45) |
| `just harness cores --free <name> --ledger <file>`, `cores --held --ledger <file>` | gives `<name>`'s cores back; lists the holders, `name<TAB>cpu-list` a line. A round keeps one ledger beside its sheet |
| `python3 scripts/guarantees.py --write\|--check` | docs/guarantees.md's numbers block, and the counts README.md, CHANGELOG.md, docs/design.md, docs/roadmap.md and the landing page mark `<!-- n:<key> -->` (scripts/pages.py); `--write` rewrites both, owed after a corpus case, std module or core.md rule; `--check` (in `just harness lint`) fails naming the line on a stale number, a cited `theorem` not under model/KW, a §8 monitor with no row, or a public page's link to a missing file, heading or private record; `scripts/guarantees_test.sh` shows each refusal |
| `just records next\|check\|fold\|placeholders` | the integrator's fold of a round's side files into the decision log and docs/backlog.md, and its checks ([below](#just-records)); `scripts/records_test.sh` in `quick` and `check` |
| `just coverage` | tarpaulin line coverage → target/coverage; unreached lines are guaranteed survivors |
| `just selfhost [suite…]` | the suites of `selfhost/` (`selfhost_suites`, or the ones named), which a landing runs only where it changes `selfhost/` or those suites, each a sample where the whole takes over ten minutes ([below](#just-background)) |
| `just selfhost-build <main.weir> <out> [flags]` | a program compiled by the compiler written in Weir (`selfhost/asm.weir`), in seconds: target/selfhost/asm, which `weir build` makes the first time and which makes itself again after a change |
| `just bootstrap [word…]` | the toolchain written in Weir makes itself: `weir1`, then `weir2` by `weir1` and `weir3` by `weir2`, which must be one file, with no C toolchain ([below](#just-bootstrap)) |
| `just rt-jitter [runs]` | the programs of tests/cases/native/woken.case, `runs` times each (12) on both native runtimes and devices, with a pause at every lock and step of a nap: one that hangs lost a wake (`scripts/rt_jitter.py`; a step of `just background`) |
| `just install-self [dir]` | the `weir` written in Weir, one file, into `~/.local/bin` or `dir`; `just bootstrap` first where the last is older than its sources |
| `just release-self`, `scripts/release.sh <weir> [dir]` | the self-hosted `weir` for Linux on x86-64 and aarch64, each in a `.tar.gz`, and SHA256SUMS, in target/release-weir; the same commit gives the same bytes; refuses a tree with changes |
| `scripts/seed.sh <weir> [dir]` | this tree's self-hosted `weir` from an earlier one, with a POSIX shell alone; `SEED_CHECK=0` leaves out its check of its own source |
| `scripts/arm64.py make --weir <self> --oracle <weir> --out <dir> [--sample K]`, `run <dir> [--under <qemu>] [--times N]` | the A64 backend and runtime: `make` compiles tests/selfhost_native and every Kth accept case for aarch64 Linux, without `-O` and with it, by the backend and by clang, beside the interpreter's outcomes; `run`, on such a machine, holds each to them, a program with threads N times to the outcomes `weir explore` finds. CI runs both |
| `just lint` | `cargo fmt --check`, clippy and `just harness lint` |
| `just by=self quick\|rebless\|lint\|selfhost-build` | the recipe by `target/selfhost/weir` with no cargo and no clang (`WEIR_BY=self` for a shell; `scripts/by_self.sh`, whose `$WEIR` names another); the last lines name what still needs the Rust crate and was not done |
| `just unicode [--write]` | whether the tables of std/unicode.weir, std/debug.weir, std/ucd.weir and std/width.weir, and the programs of tests/std that ask them at their edges, are what tests/unicode/ucd/ gives (selfhost/unicode.weir, by any `weir`, in seconds); `--write` makes them so. A new version of Unicode: its files as tests/unicode/ucd/README.md says, then `--write`, then `weir interface --bless` for each module whose `pub` items changed |
| `just playground` | build the site into playground/web/ (static; [below](#just-playground)) |
| `just tree-sitter` | the tree-sitter grammar (editors/tree-sitter-weir, `scripts/tree_sitter.py`): `tree-sitter generate`, `tree-sitter test` (its `test/corpus/`), then parse every tracked `.weir` file but spikes/ and the `//~ ERROR S-Parse` cases, and every ` ```weir ` program of docs/tutorial.md and docs/reference.md; each `ERROR` or `MISSING` node is listed as `file:line:col: ERROR` and fails it; last line `tree-sitter: corpus ok; <n> files and <m> doc programs parse …`. Needs the `tree-sitter` CLI (0.25 or later) and a C compiler; not part of `just check` |

#### just quick

It runs:

- corpus (or cases matching pat), spec, examples, cli, laws, std_demand (demand-driven lowering over every tests/std program, example and surface accept case), 600-program sweep, 1000-mutant fuzzer smoke;
- then the harness lint and `scripts/harness_test.sh` (its line budget, above, and the planted refusals of `host`, `cores` and the rule markers), and `scripts/guarantees_test.sh` (docs/guarantees.md's check, above);
- `scripts/land_test.sh` (below);
- `scripts/background_test.sh` ([`just background`](#just-background));
- `scripts/metrics_test.sh` (`scripts/metrics.py`'s command-line forms);
- `scripts/weir_mutants_test.sh` (below);
- `scripts/handoff_test.sh` (below);
- `scripts/rule30_test.sh` (build.rs: an optimized build under `CARGO_INCREMENTAL=1` fails naming rule 30 and decision 3859; one under `0`, unset, or a debug build passes);
- `scripts/records_test.sh` ([`just records`](#just-records));
- `scripts/perf_counted_test.sh` (bench/perf_counted.sh, the benches' reading of `perf stat -x,`: a hybrid CPU's line per PMU, the one not run on `<not counted>`, gives the counted value, two counted lines their sum, and an event with none fails naming it);
- `scripts/bootstrap_test.sh` (scripts/bootstrap.py's choice of what makes `weir1`, with no build: the last `weir`, the Rust one where there is none or that one is too old, and exit 2 where `from=` named it);
- `scripts/selfhost_tool_test.sh` (scripts/selfhost_tool.py's refusals, by two programs that stand for the two `weir`: a line that differs and is not known, and an interface known to differ that does not say who looked at it);
- `scripts/landed_test.sh` ([`just landed`](#just-landed) on a repository of its own: what landed goes, what is changed, locked, in use or just touched stays);
- and `cargo fmt --check`.

All of it in the `gate` profile `check` uses (optimized, assertions and overflow checks on, never incremental: the recipe exports `CARGO_INCREMENTAL=0`; decision 6901);
with patterns, the debug build, whose rebuild is cheaper when a few cases run.
At ae8ecb27c on 4 cpus of a loaded host a one-line edit costs ~860 CPU-s of rebuild and ~1,270 of suites, about 10 min (the debug build: ~185 and ~7,280, about 32 min);
every suite runs even after one fails, each failure named `quick: <suite> FAILED`, then a line of per-suite seconds;
last line `quick: ok` or `quick: FAILED (exit N)`.

#### just check

It runs:

- markers;
- harness lint, `scripts/harness_test.sh` and `scripts/guarantees_test.sh`;
- `scripts/land_test.sh`;
- `scripts/background_test.sh`;
- `scripts/metrics_test.sh`;
- `scripts/weir_mutants_test.sh`;
- `scripts/rule30_test.sh`;
- `scripts/perf_counted_test.sh`;
- `scripts/bootstrap_test.sh`;
- `scripts/selfhost_tool_test.sh`;
- `scripts/landed_test.sh`;
- `scripts/handoff_test.sh`;
- `scripts/records_test.sh`;
- `just rule19-test`;
- `just playground-test`;
- fmt;
- clippy -D warnings (clippy.toml's `disallowed-methods`: the library calls what std panics on in the playground's wasm engine (the clock, threads, sleep, the temp directory, the pid) only under an `#[expect]` saying why the engine never gets there; decision 6776);
- every suite in the `gate` profile (optimized, assertions and overflow checks on; decision 4571);
- stable build;
- release sweep;
- the route matrices' samples (`just matrices --gate` on the release build: 49,279 programs, 395 CPU-s cold on 8 cpus at `38c1220ec` with the product's pair rows; decisions 7665, 8269;
  the product's 10,000 of 120,622 programs since, 75.1 CPU-s cold on 4 cpus at `e8f15bc23`, decision 8462) and `scripts/matrices.py selftest` (decision 8220);
- fixed 130000-mutant fuzzer set (`just mutate-set`);
- Lean;
- model-diff.

Its optimized builds run under `CARGO_INCREMENTAL=0` whatever the caller exports (decision 3859);
last line `check: ok`.

#### just handoff

The gate a stream owes before it hands its branch off (docs/agent/rules.md 38, 46), from one command, so it can be started in the background before the stream's last writing and read from one line.
In order, each step run whatever an earlier one found: `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`, every test binary (`cargo test --profile gate --no-fail-fast`), `just quick`;
with `base`, when model/ changed since it, `just model` then `MODEL_DIFF_PIN=1 just model-diff` (model-diff builds only `kw`, so a proof broken by a changed function shows only here; decision 10030), else `handoff: model/ unchanged since <base>, no model build`;
with `base`, when src/check/, scripts/matrices.py or tests/matrices/ changed since it, `just matrices` over the justfile's `check_matrices`, the list `just land` runs for a src/check/ change (step `matrices`, failing as `handoff: FAILED (matrices)`; decision 10056), else `handoff: src/check/ and the matrices unchanged since <base>, no matrices`;
with `base`, when playground/ changed since it, `node --test playground/` (step `playground`, failing as `handoff: FAILED (playground)`), else one `no playground check` line.
No mutation pass, with a base or without: survivors are found by [`just background`](#just-background) on master, after the landing.
Without `base` one line says neither the model build, the matrices nor the playground check ran: a branch that changes src/ or model/ owes `just handoff <base>`.
First line `handoff: gating <sha>` (`with uncommitted changes` when the tree is dirty: the result then describes no commit); one `handoff: <step> exit=<n> (log target/handoff/<step>.log)` per step;
last line `handoff: ok`, or `handoff: FAILED (<steps>)` with exit 1.
`scripts/handoff_test.sh` (in `quick` and `check`) runs the recipe in a scratch repository with a stubbed `cargo` (no mutation recipe is called, a src/ change or none): last line `handoff_test: ok`.

#### just records

The integrator's records of a round, mechanical so that no agent folds by hand (docs/agent/loop.md "Close"; docs/agent/rules.md 7, 15).
A side file, `proposed-decisions-<Name>.md` at a stream's tree root, is: the line `# Proposed decisions: <Name> (round r<N>)`, the line `range: NNNN-NNNN` (the stream's numbers), `## Decisions` with the entries, then `## For the integrator`.
An entry is one paragraph, `NNNN. *Title (files; cases).* Body.`, which may go on in lines indented by exactly two spaces (docs/process.md §7).
`## For the integrator` holds free notes, then `### Backlog` (`- *Title* (decision NNNN): its smallest next step`), `### Known issues`, `### Facts dug for`, `### Rules that bit` and `### Warts met` (what the language or std made awkward to write), each `none.` when empty.

- `next [n] [--tree <path>…] [--branch <name>…]` prints the next free decision number, or a free range of `n`, above docs/decisions.md, docs/decisions/ and every side file (its entries and its declared range) in this tree, the trees and the branches named.
- `check <side-file>…` prints one line per defect and exits 1: the form above; numbers in the range, ascending, not in the log, proposed by one file; a hole title `scripts/metrics.py` counts (`is_hole`) and that names its finder; `**Closes:**` and `**Holes examined:**` lists that parse, right after the title; no instruction to the integrator inside an entry (rule 15).
- `fold --round L<N> [--dry-run] <side-file>…` writes each entry not yet in the log into docs/decisions.md in number order, before `**Known gaps.**`, one sentence per line.
  Past the live file's 400 KB it moves the oldest entries verbatim to a part `docs/decisions/<first>-<last>.md` until 360 KB remain.
  Each backlog item becomes docs/backlog.md's next `## L<N>` item, `N. *Title* (stream <Name>, decision NNNN): "step"`, the section made when absent.
  The known issues, facts, rules that bit, retrospective lines and free notes go to `records-inbox-L<N>.md` at the tree's root, for the integrator to place by hand.
  It writes nothing else, refuses a number at or below the last part's largest, skips what is already there (a second fold changes nothing), and ends with the lint's log checks and `scripts/metrics.py`'s counts.
  `--dry-run` prints the diff instead.
- `placeholders` fails on a tracked document holding `PLACEHOLDER` followed by `(`, or an upper-case word and then `PLACEHOLDER`, the markers the r8600 and r8900 closes left; `just harness lint` runs it too.

Run `check` first: `fold` reads r8900's older forms too (`## Backlog` and `## Known issues` as top-level sections, `**Title.**` items, lines after an entry carried verbatim), which `check` names as defects.
The side files a past fold read are kept in `spikes/r<N>-records/` (r8900's, r9200's): replay a fold from there, not from the stream branches, whose copies may differ.
`scripts/records_test.sh` runs every command over a scratch repository: last line `records_test: ok`.

#### just land

No mutation pass, no fixed mutation set and no fuzzer runs in a landing: they are [`just background`](#just-background)'s, on master, and never block or fail a landing; a landing leaves `refs/weir/mutated` where it was.
Refuses a checkout with uncommitted changes (rule 19), a branch that adds nothing to it (`land: nothing to land`) and a second landing while one holds `.git/weir-land.lock`.
The merge is made and gated in the landing tree, a detached worktree beside the repository (`<repository>-landing`, made on first use with the checkout's `model/.lake` copied in, then reset at every landing;
only the recipe writes it;
its `target/` serves every landing, and each step's log is `target/land/<n>.log` there);
a branch that does not merge cleanly is refused.
Its steps, each in its own process group, numbered (logs, failures) in this order whatever order they end in:

- `cargo fmt --check`, `python3 scripts/harness.py lint` and `python3 scripts/land_reads.py check` (below), one after the other (a failure of one stops here, before the build);
- release build (a failure stops here);
- `just rebless --but-model`, the blessing (below);
- when it touches `playground/`, `node --test playground/`, the page's own tests;
- when it touches `src/`, `tests/` or Cargo's files, `just stable`: stable's borrow checker refuses code that the pinned nightly takes, and users and the macOS build have stable;
- when the merge touches `model/`, its pin inside.txt aside, `just model` (every proof, `--wfail`, no `sorry`: rule 29, since two proof branches each built alone merge unbuilt and `model-diff` builds only `kw`;
  Lake's content-addressed cache, one for every checkout, gives each module that any of them built with the same text over the same imports: 228 jobs in 4 s in a new worktree of a proved tip).
  It runs from the end of the seconds-long checks, in a copy of the merge's `model/` (`just model target/proofs/model`), beside the build and model-diff (decision 16408);
- `MODEL_DIFF_PIN=1 just model-diff` (re-pins `model/inside.txt`, fails on a disagreement);
- fail when the blessing or the pin moved or added a file a person judges (the branch merges master and runs `just rebless` in its own worktree, where the moved golden or interface is reviewed; generated text, below, joins the merge instead);
- when the merge touches `model/`, its pin aside, or `scripts/matrices.py` (one moving the checker alone leaves it to `just background`, decision 16341), `just model-matrices-diff` (`kw` against weir over every route matrix's programs inside Kernel W, decision 8160: a row of `model/matrix-disagreements.txt` no longer reported, a new disagreement or an `unclassified` row fails the landing;
  498 s wall on 10 hyperthreads with weir and `kw` built, 232,401 programs, 16,543 inside, at `1f87909d5` with decisions 8168 and 8169),
  and when it touches only matrix directories, `just model-matrices-diff <names>` over the matrices whose directory it adds or changes;
- `just matrices <names>` on the landing tree's release build (`WEIR` unset) over every matrix whose directory the merge adds or changes and, when it touches `src/check/`, the 13 loan and entry matrices (depth, handle-copy, state-handle, op-result, op-result-field, loan-lent, loan-hunt, loan-handle-field, holder-write, entry-identity, entry-hunt, entry-child, entry-exit;
  609 CPU-s at the base) and the product matrix (262 CPU-s at `38c1220ec` with its pair rows and guard writers, decisions 8260, 8269;
  830.7 CPU-s cold on 4 cpus at `68f713bf0` with its widened values, 120,622 programs, decision 8462);
- when it touches `src/`, `std/` or `tests/`, the test binaries (the suites no stream's own gate named, `--test metamorphic` among them; decision 10611) but the seven `later` names in scripts/land_dispatch.sh, sweeps `just background`'s `check` runs on master (decision 16340);
  of those, `std_demand` runs where the merge moves a `std/` module, over the programs naming it (`WEIR_STD_DEMAND_SINCE=<the commit landed on>`, decision 16407);
  `cargo test --profile gate --no-fail-fast` builds them and runs the doc tests, its runner recording how cargo runs each binary (directory, environment, arguments) and running none;
  then each binary runs as recorded, on cpus of its own (below), and the step fails when its build or any binary failed, ``(exit 101; log <n>.log; failed: <n>/<binary>.log …)``;
  `--test native` runs under `WEIR_NATIVE_SINCE=<the commit landed on>`: its differentials build at -O0 alone, and, unless the merge touches the backend, the interpreter, the prelude or `std/` (`RUNS_ON`), those over whole sets (the corpus, tests/std, the surface cases, the generated seeds) cover the programs it changes and a tenth of the rest, another tenth each landing; `just background`'s `check` runs all of it at -O0 and -O2;
  `WEIR_TEST_SMALL_HOST=1` leaves the self-hosted toolchain out of its `contract::checked_programs_lower`, which lowers it in more memory than a 16 GB host has (GitHub's runner);
  `bash scripts/land_dispatch.sh <tree> <logs dir>` runs the binaries of a built tree the same way, alone;
  `<n>.log` ends with a line a binary: its exit status, seconds, CPU-seconds, cpus and log.

While a landing runs, what else works in the repository's worktrees or their scratch under /var/tmp gives way to it (scripts/land_aside.py, decision 17065): the landing and they are put in two control groups of the user's own systemd, the first with a hundred times the weight of the second, so the others have the cpus as the landing leaves them.
Nothing is ended or pinned, what stands in the checkout itself (a shell, an editor, its `weir lsp`) is left alone, and without a user's systemd the landing says that nothing holds the other work back. `WEIR_LAND_ASIDE=no` leaves all of it alone.

The order they start in (decision 10610): the checks; `just model`, the release build and the test binaries' build, then the self-hosted compiler and the programs its suites run; once the release build passed, the blessing beside model-diff;
once the blessing ended, what it moved is read (the pin, in model/, once model-diff ended: no other step writes there) and every other step starts, `model-matrices-diff` once model-diff ended, each test binary once built.
Of the test binaries the short ones start first, the cheapest before the others (decision 17067): those that spent at most 650 CPU-seconds at the last landing (`SHORT`, scripts/land_sched.py), 28 of 41 and 3 % of the work; a long one starts once each of them runs.
The cpus are the caller's affinity mask, a core's two threads together (decision 10613):
each test binary, the matrices and `model-matrices-diff` hold whole cores of their own, as `scripts/land_sched.py plan` decides (decision 12350): its width is its share of the mask in proportion to the CPU-seconds it spent at the last landing among all the work left, the binaries still building and what the running jobs have left counted;
the costs are in `.git/weir-land-costs` (read from `times`, so a new landing tree plans with the old one's; a job never recorded is taken as the costliest), and no job is planned to end the work in under a minute;
the queued jobs whose longest case outlasted the rest of their work on their width start first, the longest first, then the costliest, each once half its width is free, and behind one that cannot, a job starts only on its whole width;
a job takes the cpus freed later up to its width, its processes re-pinned, before any queued job starts;
once none is queued, freed cpus go past a width, to the running job with the most work left a cpu (decision 16347): `par_map` (tests/common/) and `scripts/matrices.py` run a case on each cpu the process holds, read between cases, up to `WEIR_TEST_WIDEST`, and leave their longest case's seconds in `WEIR_TEST_LONGEST`;
a libtest binary's own threads (`RUST_TEST_THREADS`) are counted at its start;
the builds and the model's steps run on the cpus no step holds.
A landing runs the checkout's recipe and scripts, not the merged tree's: a change to `land`, `scripts/land_sched.py` or `scripts/land_dispatch.sh` takes effect at the landing after its own.

Generated text never refuses a landing (decision 16346): the marked counts of the public pages and the block of docs/guarantees.md, the case lines of docs/corpus.md, `src/stdlib/checked.txt`, and an interface file each of whose `pub` items reads as in one of the two merged commits.
`scripts/land_generated.py` settles a conflict there, unless a hand-written part conflicts too; the landing computes the text on the merge, the counts before the lint and the rest in the blessing, and amends the merge with it, `land: the merge holds what was generated on it: <files>`.
Goldens, `model/inside.txt` and an interface item with a text neither merged commit has still refuse.

A landing stops at a failure (decision 17067): what failed is said at once (`land: <suite> failed, <n> binaries to go`), nothing long starts any more and what is long and running is ended (`land: stopped at a failure; not run to their end: <steps and suites>`), as is all the rest when a step before the suites failed or the blessing moved a file. The short suites run on, for the cheap failures to be known together.
Landed again, the branch runs what failed, what was stopped and what its mend is read by.

A landing keeps what passed before (decision 16345). `.git/weir-land-verdicts` holds, for each step and test binary, the git tree it last passed on, the files the blessing moved included, a failure forgetting it;
a verdict is kept, `land: <step> kept from <tree>`, where that step or binary reads none of the paths in which the tree now gated differs from that one, by the two tables of `scripts/land_reads.py`: `READS`, who reads a path (`tests/cli/`, `tests/native/`, …), and `UNREAD`, who does not (`selfhost/`, `tests/corpus/`, `docs/`, …; decision 17066); a `tests/<suite>.rs` is its suite's.
So a landing refused or stopped, mended in what one suite reads, runs that one, what it had not judged, and nothing else: a line of selfhost/run.known is `selfhost_run`'s and `spec`'s.
A path in neither table is every suite's: `Cargo.*`, `src/`, `std/`, `tests/common/`, a script, the recipe; so is a file outside src/ that src/ compiles in (docs/core.md); a suite the tables do not name reads everything. Another compiler, or an edited recipe or dispatcher in the checkout, keeps nothing.
The format, the lint, the two builds and `--test spec` always run, the builds over what changed alone: the merge is made beside the landing tree, whose files move only where they differ from the last landing's.
`land_reads.py check` fails when a suite, a module of it, or `src/` names a path of `READS` its row does not list it for: a new reader adds itself to the row.
The tables are what the suites do: `just land-reads [<suite>…]`, a step of `just background`, runs each test binary once under `strace` (scripts/land_trace.py) and fails for a file one opened that the tables say it does not read.

`just rebless` regenerates what a change moves and no hand writes: the `.iface` files of std, selfhost/ and wgrep/, `src/stdlib/checked.txt`, docs/corpus.md and docs/rule-examples.md, tests/cli/'s cost-report, `weir doc` and inline-hint goldens, `model/inside.txt` and the numbers of docs/guarantees.md.
Six programs' loads, each in a copy of the sources, side by side, say the interfaces of selfhost/; one after another they were ten minutes of every landing.
It lists the files that moved and fails, naming it, when `LAZY_STD_USES` (src/surface/lazy.rs), which is written by hand, is stale; `--but-model` leaves out the pin, the numbers and those two.

Any failure exits 1 with the checkout untouched (its commit, clean), one `land: FAILED: <step> (exit N; log <path>)` line per failed step, last, in the steps' order;
Only after every step passed is the checkout fast-forwarded to the gated merge (refused if it moved meanwhile), `land: <branch> merged as <sha>`;
a branch that moved while it was gated is merged as it was when gating began, and the landing fails with ``land: FAILED: <branch> is merged as it was when gating began (<sha>), but it moved to <sha> meanwhile; land it again for the commits after``;
last line `land: ok`.
A SIGTERM or SIGINT stops every running step's process group, waits up to ten seconds for its processes to end (`weir explore` ends the path it is on, holding the lock meanwhile), kills what remains, and exits 143 with `land: interrupted; the checkout stays at <sha>`;
the next `just land` reports the interrupted landing from `.git/weir-land.state` and resets the landing tree.

`scripts/land_test.sh` (in `quick` and `check`) runs this recipe over a scratch repository with a stubbed `cargo` (two test binaries), `model`, `model-diff`, `model-matrices-diff` and `matrices`, and `mutants-owed`, `mutate-set` and `weir-mutants` stubs that leave a marker when called:

- a failing case, a format error, a stale blessing, a failing matrix the branch adds, a failing proof, a failing `model-matrices-diff`, a dirty checkout, a conflict and a SIGTERM mid-gate each leave the checkout at its commit;
- a checker change runs the 14 matrices with `WEIR` unset;
- a branch changing `src/` lands calling no mutation recipe, `refs/weir/mutated` where it was;
- a branch changing `model/` runs `just model`, in a copy and before the build ends, and one changing only `docs/` does not;
- one moving a std module runs `std_demand`, and one changing only `src/` does not;
- a branch changing `model/` runs `model-matrices-diff` whole and one adding a matrix runs it over that matrix, while one changing only `docs/` or `src/` does not;
- a branch that gains a commit mid-gate lands as it was, and the last line names the move;
- each test binary runs from the landing tree with cargo's environment, and one failing while the other runs leaves the other to run to its end, the last line naming the failed one's log;
- a SIGTERM while the playground check and a test binary run stops both, and no landing calls a mutation recipe;
- a good branch lands;
- `scripts/land_sched.py replay` over a real landing's binaries meets its bound;
- last line `land_test: ok`.

#### just landed

A branch has landed when master reaches its tip, when a commit of master has the very tree of its tip, as a landing of many commits in one leaves it, or when a branch that has landed reaches it.
`just landed` lists, and with `--clean` removes: a worktree of a landed commit with its `target/`, unless a tracked file in it is changed, a process stands or runs in it, it is locked (`git worktree lock <path>` keeps one) or it was touched in the last day (`--idle <hours>`); the trees that the recipes keep, `<checkout>-landing` and `<checkout>-background`, never go;
then each landed branch no worktree holds; then on GitHub each `gate/` and `bless/` branch whose commit has landed or is a week old. A worktree's files that are neither committed nor ignored go to `.git/weir-landed/<worktree>/`.
With them goes what builds left that none will read (scripts/spent.py): of Lean's cache under `~/.elan`, what no worktree's build of model/ names and is a week old, which a build would make again; and under `/var/tmp` (`--scratch <dir>`) each `weir-mutants-<pid>` whose process is gone.
A stream that wants to keep its worktree and the build in it locks it, `git worktree lock --reason '<why>' <path>`, and unlocks it at its close; else it has a day from its last commit, `git add` or checkout there.
A branch comes back by `git branch <name> refs/weir/landed/<name>/<commit>`. `just land` ends with `--clean`; what goes wrong there is said and fails no landing.

#### just deep

Off the critical path: what [`just background`](#just-background) runs on master, and what a person may run in a worktree; no landing waits for it.
First refuses a `TMPDIR` on tmpfs ([`just weir-mutants`](#just-weir-mutants)), before anything else, since `mutants-owed` runs hours in.
Refuses the main checkout (rule 34; `WEIR_GATE_HERE=1` overrides), then check (stops there if it fails), then every step whatever an earlier one found (the private recipe `_deep-steps`, which `background` runs too), one `deep: <step>: exit <n>, <s> s` line each, failures listed at the end:

- every route matrix whole (`just matrices` on check's release build, whose cache holds the samples check ran: a HOLE row not in `tests/matrices/known-holes.txt` fails it;
  at 21e13b48c 172,686 programs, 2,934 CPU-s past the samples' 268, 1,592 s on 2 hyperthreads; decision 7902);
- what is written in Weir against the Rust it mirrors (`cargo test --profile gate --test selfhost`, `--test selfhost_fmt`, `--test selfhost_elab` and `--test selfhost_native`, [below](#just-background));
- `mutants-owed` (what no earlier pass covered, from base on), with `--no-defer`: every mutant judged;
- [`self-mutants`](#just-self-mutants): the same of the checker written in Weir and its interpreter;
- 100000-program sweep;
- 10-minute fuzzer on seed (fresh from /dev/urandom unless given, printed);
- AFL smoke;
- playground smoke (the page's engine = `weir`, both of selfhost/);
- `just broken-loans`: a read of a borrow that a write ended, put into every function of std/ and selfhost/, which both checkers must tell (a function either does not judge fails it; 17801);
- `just rt-jitter 24` (a lost wake of either native scheduler);
- `just land-reads` (what the suites open, against the tables by which a landing keeps their verdicts);
- native and model differentials.

#### just background

The mutation pass and the long sweeps and fuzzers, off the critical path: run on master, on an idle host or overnight; a landing never waits for it, and it never waits for a landing.
`just background [jobs]` resets `<repository>-background`, a worktree beside the checkout made on first use (the checkout's `model/.lake` copied in), detached at master's commit, and runs there at idle priority (`nice -n 19`, `ionice -c 3` where it works, and a user systemd scope with `MemoryMax` three quarters of the memory where `systemd-run --user --scope` works):
`just check`, then `deep`'s other steps from `refs/weir/mutated` as the base, every one whatever an earlier one found (a failed `check` stops nothing here, as it stops `deep`), on a fresh seed; the steps are master's recipes, the tree's justfile.
`TMPDIR` unset or on tmpfs becomes `<repo>-background-tmp`, outside every repository; the main checkout's refusal does not apply (the tree is a worktree).
The report is one file outside every worktree, `<git common dir>/weir-background/<commit>.md`, with `last.md` linking to the last, and the logs beside it in `<commit>/` (`<nn>.log` a step, `steps.tsv`):
the commit, the base, the seed, whether `refs/weir/mutated` moved, a table of each step's exit status, wall seconds and log, every mutation survivor as `weir-mutants` names it (`mutants.land/<from>-<to>.txt`), or, when the pass stopped before its end (a stale `mutants/exclude.toml` entry, a failing baseline), `not judged` with `mutants-owed`'s exit and the driver's reason lines, never `none.`,
under a heading of their own the survivors of `self-mutants` that no earlier pass knew (the first 200, then their file), or `not judged` with its exit,
every finding with its replay (a fuzzer `FINDING` as `WEIR_MUT_SEED=<seed> WEIR_MUT_REPLAY=<i> just mutate 300`, or `just mutate-carriers`, `check`'s fixed set as `just mutate-set`, any other failed step as its command at the commit, with its `FINDING`, `HOLE`, `FAILED` and `panicked` lines), and the logs' paths.
Its `selfhost` step is `cargo test --profile gate --test selfhost`, the front end written in Weir (`selfhost/`) against the Rust one, which no `just check` or plain `cargo test` runs, and a landing only where it changes `selfhost/` (`test = false` in Cargo.toml):
syntax the Weir one lacks is that step's finding, never a landing's failure, and the report names every file on which the two differ, with the first difference.
Its `selfhost_fmt` step is the same of the surface reader and `weir fmt`, `selfhost/surface/` against `src/surface/read/`: `cargo test --profile gate --test selfhost_fmt`.
`selfhost/roundtrip.known` lists the corpus files known to differ (a listed file that agrees fails too) and `selfhost/std_names.weir` what the Weir one must know of std; `WEIR_BLESS=1` rewrites both.
Its `selfhost_elab` step is `--test selfhost_elab`, the elaborator written in Weir: `weirc --core` prints what `weir elaborate` prints for every program of `selfhost/`, `examples/` and the surface accept cases.
Its `selfhost_native` step is `--test selfhost_native`, the native backend written in Weir (`selfhost/compile.weir`) against `weir build`: every accept case and example it compiles, and generated programs, print, exit and allocate the same; and it compiles the lexer, the round trip and itself.
That step also has `weirc` compile itself to a fixed point, and every tracked program from its source: each runs as `weir build`'s does or is refused by name.
Its `selfhost_run` step is the interpreter written in Weir against `weir run` and `weir explore`, over every path of every corpus case but those `selfhost/run.known` lists, and its `selfhost_x86` and `selfhost_rt` steps the backend that needs no LLVM and the runtime that needs no C.
Its `selfhost_programs` step has the Rust `weir` check every program of `selfhost/` clean and current and run its `#[test]`s.
Its `selfhost_lines` step holds the `weir` written in Weir to the Rust one over every case, example and module of std, by each line of `tests/selfhost_tool.d/*.list` that only reads its file (`scripts/selfhost_tool.py --files`), all of them in `just land` too.
Its `selfhost_tool` step does by every other command line there (`--but-files`) and every session of `tests/lsp-sessions/` (`scripts/lsp_replay.py`, recorded by `scripts/lsp_record.py`).
What still differs is in `tests/selfhost_tool.d/known` and `tests/lsp-sessions/known`. What the checkers say apart is in `tests/selfhost_check/known`. A line of these lists that agrees fails too, but in a sample, which only notes it; `WEIR_BLESS=1` rewrites them, those of `selfhost_run` and `selfhost_tool` with `WEIR_SELFHOST_STEP=1`.
A program of which the two `weir` print another interface is one where they believe something else of a function, and five holes stood behind such lines (decision 17843): a `weir interface` line of `tests/selfhost_tool.d/known` ends with who looked for one, by a caller that the difference would let through, and whether the self-hosted one says less (`# less: <name>`) or only more (`# more: <name>`). A blessing adds a new line without it, and the step refuses that.
`WEIR_SELFHOST_STEP=<n>` has `selfhost_run`, `selfhost_tool`, `selfhost_native` and `selfhost_programs` judge every nth case, command line, program or `#[test]`: every one in `just background`, every twentieth elsewhere. `just land` runs the suites where the merge changes `selfhost/` or `tests/selfhost*`, on another twentieth each landing, and `selfhost_lines` where it changes `src/check/`, `src/surface/`, std, an example or a case as well. Whole, each of the last three takes over ten minutes. Below 1 in 1 `selfhost_native` judges neither its two counts nor `weirc`'s fixed point.
`WEIR_LANDING`, which `just land` alone sets, has `selfhost_programs` check only the programs that the merge may break and build the `#[test]`s by the self-hosted `weir`; GitHub's gate and `just background` check all and build them by the Rust one (decision 17889).
`WEIR_NATIVE_START` and `WEIR_NATIVE_N` choose the generated programs' seeds, and `WEIR_SELFHOST_REFUSALS=<file>` writes what each refused program is refused for.
Its `checks on 4 threads` step is `--test corpus --test std` under `WEIR_CHECK_THREADS=4`, which cargo otherwise sets to 1 for every suite (.cargo/config.toml).
It exits 0 once it ran to its end, whatever it found: findings are the report's, filed as test gaps and backlog items at the next session's start.
It exits 1 when it cannot run, writing no report: `refs/weir/mutated` unset (`git update-ref refs/weir/mutated <commit>` sets the base), a background tree it cannot make or reset, or another run holding its own lock, `<git common dir>/weir-background/lock` (not the landing's).
Its `mutants-owed` moves `refs/weir/mutated` to the commit it covered once the pass ran to its end, survivors or not, so they are not run again; the survivors are in the report.
`mutants-owed` is the only recipe that marks a commit covered (`linearize` carries the ref along; no landing moves it): the background job, or a person running it.
Started detached, from the checkout (a user unit starts in the home directory and with the manager's `PATH` otherwise): `systemd-run --user --unit=weir-background --collect --same-dir -E PATH="$PATH" just background` (`journalctl --user -u weir-background` follows it), or, with no user manager, `setsid just background >"$(git rev-parse --git-common-dir)/weir-background.log" 2>&1 < /dev/null &`; no timer is installed.
`just background-report` prints `last.md`, or says no run has ended and exits 1.
`scripts/background_test.sh` (in `quick` and `check`) runs both over a scratch repository with stubbed steps and driver:
the ref unset and the lock held each exit 1 with no report; a run whose driver reports a stale exclusion exits 0, leaves the ref and reports its mutants not judged with the entry; a run with a failing `check`, a surviving mutant and a fuzzer finding runs every step in the background tree at nice 19 and exits 0, its report naming the survivor and the finding with its replay; the ref moves to master; the checkout it started from keeps its HEAD, index and files; last line `background_test: ok`.

#### just self-mutants

`just self-mutants [jobs] [check|interp] [--all]` (`scripts/self_mutants.sh`) says which line of the checker written in Weir no case holds: `selfhost/mutants.weir` builds one program that holds every mutant of `selfhost/check/` (part `check`), another of `selfhost/interp/` (part `interp`), and runs each mutant, in process, on the cases that reach it until one answers otherwise.
The cases are `tests/corpus/` and what the programs of `tests/surface/` elaborate to. It compares the rules and lines told and, of a case that is accepted, what `weir interface` publishes of it, so a mutant that changes only words of a message survives; `interp` compares what a run and a short exploration print.
A mutant first has the shortest of its cases, 2,000,000 steps' worth, then, where all let it pass, every one.
A mutant is known by what it does and by the text of its function, wherever that stands. What a pass comes to is kept in `<git common dir>/weir-background/self-mutants/<part>.record`, shared by every worktree, and the next runs only mutants that are not there: those of functions that changed. `--all` runs every one. A pass that is stopped keeps there what it came to, and the next goes on from it.
So a survivor whose function stays as it is runs again only with `--all`, a case that was added since or not.
It prints how many mutants of each module were caught, survived, are known to change nothing (`selfhost/mutants/check.known`, which says why) or are reached by no case, and lists in `mutants.land/self-<commit>.txt` the survivors that no earlier pass knew: exit 1 where there is one, 2 where it could not run.
It needs `target/selfhost/weir` of this tree, which it has `just bootstrap` make, and `clang` for the runtime's two objects. `jobs` is how many processes run at once, every core by default.
`target/self-mutants/check/program show <number> <case.w>` prints what the checker says of a case with that mutant on, 0 for none, and `program shrink <number> <case.w>` the least of the case that still tells the two apart. `program several <numbers> <cases> <from> <to>` puts all the mutants of file `numbers` on at once and prints both answers of each of those cases that they change.

#### just weir-mutants

cargo-mutants lists the tree's mutants (`.cargo/mutants.toml`'s scope, recursive, so a file moved into a directory of its module stays in it); `--re <regex>`, repeatable, keeps those whose names match.
`--re` searches each name unanchored, so `lower_interp|self_region` also keeps `lower_interp_borrow` and `self_regions`: anchor a function with its owner and `$` (`in BodyLowerer<'_>::lower_interp$`).
cargo-mutants replaces an operator in the text, not in the tree: in `a || b || c` the `&&` mutant of the first `||` reads `(a && b) || c` and that of the second `a || (b && c)`, which a probe reasoning from the parse `(a || b) || c` mispredicts.
The driver gives each a key, which says what the mutant is and never where: its description (cargo-mutants' name less `file:line:col: `, so `replace && with || in Checker<'p>::hold`), the line the mutated text starts on with each run of white space one space, which mutant of that description and line it is in its function (from 1, in source order), and a hash of the mutated text's tokens (a body, for a mutant that replaces one; a comment rewritten inside it changes no key).
A function moved to another file, re-indented, or under a renamed directory keeps every key; an edited line makes new ones.
`mutants/exclude.toml` lists the mutants no pass tests, each entry with the probe that showed it equivalent, unreachable or output only in the comment above it:
`what` is a regex searched in the description, `at` (optional) the line, exactly, and `nth` (optional, with `at`) which one of the line.
An entry that matches no mutant of the tree fails the pass before it builds (exit 1), naming the entry and, when its `what` still matches, each line the mutation is on now:
the code it was written for changed, so its reason is read again against the code as it is and the entry corrected or removed. `just weir-mutants --exclusions` checks only that, in about half a minute.
`--since <rev>` keeps the mutants whose key the tree at `<rev>` did not have among those it tested (its own `mutants/exclude.toml` applied; listed from a `git archive` of its manifest, `.cargo/` and `src/` under `TMPDIR`), one for one when a key repeats:
a moved function owes no mutant, an edited line owes its own, an exclusion removed owes what it excluded.
The comparison leaves out the type a function is a method of and reads its first parameter as `self`, so one handed to another owner (`Checker<'p>::reach(ctx: &Ctx)` to `Ctx::reach(&self)`) owes the lines rewritten for more than that and no other: the tests that reached it still do. A line whose call was respelled (`Self::reach(ctx, n)` to `ctx.reach(n)`) is rewritten, and so is a body holding one, for the mutants that replace that body. An exclusion names the owner, so its entry is reported dead and re-pointed by whoever moved the function.
A revision older than `mutants/exclude.toml` is listed by cargo-mutants under its `exclude_re`, which numbers the mutants of a line after dropping the excluded ones, so a few it tested read as owed again (six at f1898794c).
In target/weir-mutants/tree, a copy of the checkout kept from pass to pass (each file written only where its text differs, what the checkout lost removed), each mutated function becomes a `match` on `WEIR_SCHEMA_MUTANT` (the original body is the default arm), and one `gate` build into target/weir-mutants holds every mutant; an arm rustc rejects is `unviable`.
Cargo rebuilds only what a changed file reaches, and a pass over the same mutants and text (the plan's key in `pass.json`) starts from what the last build set aside (demoted functions, dropped probes, rejected arms): a pass after a corpus case is added builds nothing, one after a test file's edit only that target.
The unmutated build records, per test, the mutated functions it enters and the mutated expressions it starts to evaluate (`WEIR_SCHEMA_REACH`). A mutant runs only the tests that evaluated its expression; a whole-body replacement and an expression in a constant context, a macro or a pattern fall back to their function (none: `MISSED`, "no test reaches it"; `--all-tests` runs all, the reference to check the selection against).
That run is the baseline (a failing test exits 4). Recordings are kept in target/weir-mutants/record and reused while the whole tree, its target's compile inputs and the build's sources are unchanged; with `WEIR_MUTANTS_TRACE=on` (and strace) every file a test read is traced (`strace -f`) and keys it instead, so a recording outlives a change it did not read; a test that wrote in the tree is never kept.
The build's sources are `src/`, `std/`, `.cargo/`, `build.rs`, `Cargo.toml`, `Cargo.lock` and each target's dep-info, by content (mutants/src/sources.rs): one definition, by which `--only-test` judges the kept build too. The record line says how it keyed: `<n> to record (untraced: keyed by the whole tree; WEIR_MUTANTS_TRACE=on traces)` or `(their reads traced)`.
Tracing is off by default: it cost 37 percent more record CPU at a0cfeff10 (6,167 CPU-s against 4,506), most of it the surface harness reading every corpus case in each process, which an `--exact` run no longer does (52 traced calls a surface case, from 18,091); a sample of 30 tests a target then measured +2 to +36 percent a target, about 10 percent in all.
A canary re-records 2 percent of the reused recordings (at least 20, none over a minute of CPU) and fails the pass when one is stale; `--rerecord` records everything again. Each pass's tests get an `XDG_CACHE_HOME` of its own.
The tests known (a kept recording, or the last pass's `record.tsv`) to cost over a minute start first, longest first, with the library's never-measured tests, each on a worker of their own but one; the other workers take the tests the last pass saw fail, then those never measured, then the cheapest. The first unmutated failure stops every recording and the pass (exit 4), keeping what was recorded.
The phase prints its processes and CPU by target; `mutants.out/record.tsv` lists per test its target, name, CPU, RSS, the functions and sites it reached and whether it was recorded, reused or checked by the canary. An `impl Trait` function's operator and guard mutants run in the schema build, as arms of their expression.
A mutant's selected tests run in stages, each a process per target stopping at its first failure (`-Zunstable-options --fail-fast`, which a custom harness's `run_cases` honours as libtest does: it prints the failure and exits without waiting for the cases in flight, so a case the mutant makes diverge hides no other's failure), the mutant stopping at its first failing stage:
the tests that killed other mutants of its line (`src/surface/lower/unused.rs:540`: a site's mutants mostly subsume each other), then of its function (`mutants.out/killers.json`, kept across passes); then the tests that killed any mutant of this pass so far and, under `--since <rev>`, those the diff adds or edits (a case file `git diff <rev>` or `git ls-files --others` names; a libtest test whose module's file it names, `src/surface/lower/env/layered.rs` naming `surface::lower::env::layered::…`);
then the rest by target cheapest first in chunks of doubling unmutated CPU (4 s, 8 s, …; libtest runs a process's tests in name order, so order is across processes, and a process starts in about 0.4 s), the chunks of every target interleaved by what each has spent, every test of 30 CPU-s or more (a monolith walking all of std or every program) last.
A target with a sample in `TARGETS` (`Cases::Sample { of, run }`: `std_base`, `std_demand`) records and selects only its `of` tests spread evenly over the sorted list (as `WEIR_STD_BASE_N` picks), and of those reaching a mutant runs, past the tests tried first, the `run` cheapest by unmutated CPU; every test still runs in `just check` and `just land`.
A missed mutant whose selection held a sampled target reads `MISSED … on a sample: std_base 37 of 37 (candidates 800 of 3113)`, is listed in `sampled.txt`, and the summary says `(<k> on a sample)`.
The sizes are measured (decision 12368): of 150 mutants of src/surface/lower, samples of 50, 100, 200 and 400 loads of `std_base` killed 30, 30, 33 and 36, and 800 three more of the 400's 83 survivors (39), and the 20 cheapest reaching ones of the 400 killed 31 of the 36; of 75 mutants of `items/demand.rs`, `std_demand`'s 50 to 400 killed 24, 26, 27 and 29, its 20 cheapest 16. So `std_base` samples 800 and `std_demand` 400, each running every candidate that reaches the mutant: a survivor runs at most 800 and 400 loads where it ran 3,113 and 2,476.
timeout 60 s + 5 × the tests' unmutated CPU time over their threads plus the longest.
A stage that times out does not end the mutant: the later ones still run, and it is a timeout only if none of them fails (a remembered killer that hangs under the mutant no longer hides one that fails, backlog L33 item 16).
Once a mutant whose tests ran survives, its function's later mutants are `DEFERRED` (not run, `deferred.txt`, `"survivor"` in `outcomes.json`): the test owed likely kills them too, and 21 of round r11904's 31 survivors sat in six functions. They fail the pass as its survivor does and `--iterate` runs them; `--no-defer` judges every mutant (`just deep` passes it). A kill defers nothing.
A function returning `impl Trait`, a `const fn` or one inside another mutated function has its mutants built one at a time in the `debug` profile, incremental: up to `-j` at once, each worker in a tree and target directory of its own under `TMPDIR`, as many as the disk holds at 8 GiB each, then joining the others on the schema arms.
`debug` over `gate`: five caught standalone mutants of src/surface/lower at c4792a4df cost 284 CPU-s each judged (a rebuild of 74 to 155, the slot's first 303; tests 5.2 times slower) against 1,067 in `gate` (a rebuild of 961 to 1,090); a survivor whose tests cost more than about 200 gate CPU-s would be cheaper in `gate`.

Every test process, the baseline's and each mutant's, runs under a memory cap the kernel enforces, `WEIR_MUTANT_MEM` (a size, `16G`, `512M`; `0` or `off` none; default `10G`):
in a systemd user scope of its own, `systemd-run --user --scope -p MemoryMax=<cap> -p MemorySwapMax=0`, which execs the test in place, so its process group, environment and cpu mask are as without, and the timeout and an interrupt still kill its group (4 ms a process at a pass's start, 10 ms with three probes at once; the start of the pass says it).
A mutant that makes a test diverge otherwise grows it about a gigabyte a second until its timeout: in round r10817 the canon resolution limit's mutants took a landing's 80 GiB gate scope down with a `--test fmt` process at 62 GiB.
A process killed at the cap fails, so its mutant is caught, and the report reads `caught <mutant> (…) by <test> (killed at the memory cap)` (`"killed"` in `outcomes.json`).
The kill prints no failing test: the driver names the one libtest shows started and unfinished (it prints `test <name> ... ` first when a process runs one test at a time), else reruns the tests the process did not show passing in halves, each under a cap fitted to them (a gigabyte and twice what the tests that may run at once took unmutated), so a diverging one is killed in seconds; a misfit misnames the killer at worst, never the verdict.
It tells the cap from another kill by the scope's systemd result (`oom-kill`, also when the kernel's victim is a `weir` the test started): a signal the driver did not send reads `(killed by signal <n>, not at the memory cap)`.
The default is over twice the largest test process of an unmutated run of the targets the pass runs: `memory.peak` of each whole test binary in a scope of its own, 8 threads, sweeps skipped (`cargo test --profile gate --test <t> -- --skip sweep::` at 9ae38022d), was 4.57 GiB for `native` (all 262 tests, the slow ones too), 3.87 GiB `examples`, 1.30 `lsp`, 1.18 `cli`, 1.00 `corpus`, under 1 GiB the rest; eight jobs of 10G are a landing's 80 GiB.
`por` (8.26 GiB) and `steer` (6.34 GiB) are no target of the pass: a pass that runs them needs a larger cap. The recording prints its largest process (`largest unmutated test process <n> GiB resident (<test>)`).
A baseline test killed at the cap stops the pass (exit 4), naming the test and `WEIR_MUTANT_MEM`.
Each scope sits beside the caller's under the user manager's `app.slice`, not inside it, so a `MemoryMax` around the pass bounds the driver but not its tests: jobs × the cap does.
Where no user systemd enforces a cap (a container; probed once, by reading `memory.max` inside a scope) the driver says so on stderr and runs uncapped; it never fails for that.
An rlimit (`RLIMIT_AS`, `RLIMIT_DATA`) would not do: ThreadSanitizer builds, which tests/native.rs runs, map terabytes of shadow.

- `-j <n>` mutants at once (default cores/4), each test process on cores/n threads (`WEIR_TEST_JOBS`, `RUST_TEST_THREADS`);
- `--iterate` skips what the last pass caught or found unviable (by key, `caught.keys` and `unviable.keys`) and carries those into this pass's lists, so a slow pass can be stopped, its kills merged and the rest rerun on more cpus, losing only the mutants in flight; its missed, timed-out and deferred mutants run again;
- `--no-defer` judges every mutant (above);
- `--rerecord` reuses no kept recording;
- `--list` prints each mutant's route, and names on stderr an exclusion that matches no mutant, which a pass refuses;
- `--keep` keeps the scratch trees;
- `--only-test <target::name>` (repeatable, with `--re`) proves a kill without the fixed cost: it runs only those tests under only those mutants, each mutant's tests a process per target, and prints `caught <mutant> by <target::name>` or `MISSED <mutant>` per mutant, then `weir-mutants: --only-test: …`; exit 0, 2 or 3 as a pass. It writes nothing to mutants.out.

A pass keeps its schema build in target/weir-mutants, the tree it was built from in target/weir-mutants/tree and `pass.json` beside them: each test executable, the build's sources (above) by content, what the plan set aside, and each mutant's route and reach.
`--only-test` runs on that build while every source hashes the same in the checkout, saying so first, after syncing the checkout's other files into the kept tree (a new case file runs without a rebuild); otherwise it says what changed (`rebuilding: src/surface/lower/unused.rs changed since the last pass's build`), lists the `--re` mutants and builds the schema again, without recording, and keeps that build in turn. A standalone mutant is built alone as in a pass.
A named test whose kept recording still stands and does not reach a mutant's expression is not run under it; a mutant no named test reaches is `MISSED <mutant>: no test named reaches it (the kept recording), none ran`.
`--only-test` does not first run the named tests unmutated: a test that fails without any mutant is reported as the killer of each, so run it once on the checkout before reading the proof.

Every mutant that timed out is then rerun once at a quarter of the jobs (at least one), each test process on cores/that threads (decision 9910: the pass's own load slows tests past a timeout that does not scale with it; at 32 jobs a landing listed 7 timeouts that 8 jobs caught, decision 9205);
its rerun's judgment replaces the timeout, and the summary line ends `(<n> timeouts rerun <j> at once, <k> of them caught)`.
Writes `mutants.out/` (the previous one to `mutants.out.old`): `caught.txt`, `missed.txt`, `timeout.txt`, `unviable.txt`, `deferred.txt` appended as each mutant is judged and rewritten from the final judgments at the end, `rerun.txt` (the mutants rerun), `sampled.txt` (the missed ones on a sample), then `outcomes.json` (`"rerun": true` on those, `"cpu_secs"` of each mutant's build and test processes, `"sample"` of a missed one) and `killers.json`;
the summary line adds `, <d> deferred` when some are; exit 0 all caught or unviable, 2 some missed (a deferred one always has its survivor), 3 timeouts (after the rerun), 4 a test fails unmutated, 1 other errors.
`scripts/weir_mutants_test.sh` runs the driver's tests `rerun_catches_a_timeout` and `rerun_times_out_twice`, then `mutants-owed` and `mutants-diff` over a stubbed driver reporting both passes: their summary, exit status, the ref's move and the marked listing.
It runs the driver's `run::tests` (the stage order and a sample), `defer_*` (a survivor, on a sample or not, defers its siblings, which fail the pass and are no key `--iterate` skips; `--no-defer` judges them),
`branch::tests`, `prove::tests` (`--only-test` on the kept build until a compiled source changes, a named test run only where its kept recording reaches), `sources::tests` (a build's sources), `compile::tests` (a target's sample), `suite::tests::long_tests…` (the record order) and `a_synced_tree…` (the kept tree rewrites only what changed), and `mutants-owed` over a stub pass whose listing marks a survivor on a sample and a deferred sibling.
It also runs the driver's `cap_*` tests over a stub test binary under a 64M cap: a mutant under which one test reads /dev/zero into memory is listed `caught m (…) by t::grows (killed at the memory cap)` within seconds and the pass exits 0, the same test growing unmutated fails the baseline naming the test and `WEIR_MUTANT_MEM`, the timeout kills a test's children inside its scope, and with no `systemd-run` on `PATH` the cap is off, said on stderr (a host with no user systemd skips the capped half, saying so).
The driver is outside the root crate's clippy gate: `cargo clippy --all-targets` run inside mutants/ picks up the root clippy.toml's disallowed methods (`std::process::id`, `std::env::temp_dir`) and fails on the driver's own code (22 errors in its bin target in round r9800).

Every recipe that reaches the driver (`weir-mutants`, `deep`, `mutants-owed`, `mutants-diff`, `mutants`) depends on the private recipe `_tmpdir-on-disk`, so it refuses a `TMPDIR` on tmpfs, and an unset one when `/tmp` is tmpfs, before it does anything else:
exit 1, with a line naming docs/agent/rules.md 21 and the fix, `TMPDIR=/var/tmp/<round>/<name>` (parallel agents' scratch trees filled `/tmp`'s inodes and failed gates mid-run).
`scripts/weir_mutants_test.sh` (in `quick` and `check`) runs those recipes in a scratch directory with a stubbed `cargo` and driver:
with a `TMPDIR` on a tmpfs mount each of them exits 1 with that line and nothing else (no build), one on disk lets `weir-mutants` reach the driver with its arguments as given, and an unset one is refused exactly when `/tmp` is tmpfs;
last line `weir_mutants_test: ok`.

`land`, `deep` and `model` also depend on the private recipe `_host-room` (`python3 scripts/harness.py host --gate`): above 95 percent of btrfs metadata, where a full build fails with ENOSPC whatever `df` shows (round r9200 at 36.1 of 37.5 GiB), they exit 1 naming docs/agent/rules.md 25 and the commands to free it.
`btrfs filesystem df <path>` runs unprivileged on this host and prints the line it reads, `Metadata, DUP: total=37.51GiB, used=31.27GiB` (83 percent at 6492046d0).
`scripts/harness_test.sh` plants the refusal, a pass at 95 percent, and the skip off btrfs.

#### just matrices

Each generator's `--emit` programs `weir check`ed by `WEIR` (default: the tree's release build, built first), and `weir run --unchecked` and `weir explore --unchecked --jobs 1` (fuel 300 000, 120 s each) run on every accepted one.
A HOLE (accepted, a monitor fires) or a check that neither accepts nor rejects fails it unless `tests/matrices/known-holes.txt` (or the file `WEIR_KNOWN_HOLES` names: a scratch copy, to show an unlisted row fails) lists the row with its decision;
a listed row that no longer fails fails it too (delete the line).
A program that does not parse (`W-Parse`, or any `S-` rule of a surface program: it never reaches the checker's rules) fails it whatever the list says (decision 8220), as it fails `scripts/matrices.py emit` and `diff`;
`scripts/matrices.py selftest` (in `just check`) shows each of the three refusing one.
The audit (decision 8281): each generator's docstring declares the rules its rows are about on one line `Subject rules: R-… …`,
and the run fails on a rejected program none of whose rules (an `R-Bound` also counting the rule its message names after `required:`) is in that list, on a matrix run whole that accepts no program, and on a generator with no such line;
no list excuses one (fix the generator, stop emitting a row the language cannot spell, or add the rule to the line with the reason in the docstring).
`--gate` checks the rows of its sample, and the accepted count only of a matrix it runs whole;
the selftest shows the oracle refusing each of the three.
`--gate` takes `list.txt`'s per-matrix sample (every known row included).
Results cached per (binary, program) hash in `target/matrices/cache/`;
a failing program copied to `target/matrices/failed/`;
`WEIR_TEST_JOBS` workers (default: the affinity's cpus);
one line per matrix (programs, accepted, unparsed, failing, known, audit, CPU-s), last line `matrices: ok` or `matrices: FAILED (<n> rows)`.
`python3 scripts/matrices.py emit <dir> [name…]` writes the programs alone, every matrix's or those named; every matrix at once runs for many minutes (the product matrix alone is 120,622 programs), so a differential over a few matrices names them (`emit <dir> noalias handout`).

#### just matrices-diff

Both binaries are run on the programs the checkout's generators emit, so a rewritten generator's rows are not compared with the rows it replaced.
The programs by class (HOLE, closed, PRECISION, gained, output-only, ERROR, UNPARSED) on stdout, 20 a class, and whole in `target/matrices/diff.txt`;
fails on a HOLE the known list does not hold, on every HOLE the base refused (decision 7376), on a check error and on a program the new binary does not parse;
last line `matrices-diff: ok` or `matrices-diff: FAILED (…)`.
`scripts/verdict-diff.sh <base> <new> <out>` (`CORES`, `JOBS`) compares `weir check`'s exit and output over the whole repository and the matrices' programs.
Its list is 303,257 programs at decision 12676, 291,849 of them the matrices': about 70 minutes on four cpus with one `gate` binary; without the matrices, 11,408 programs in about 5 minutes on three cores with three binaries.
Its file list is sorted, so the route matrices' programs, absolute paths under `<out>.gen`, run first, and a killed run has compared no repository program.
It emits every route matrix; `scripts/matrices.py emit <dir> <name>…` emits only the named ones, for a run restricted to them.
At ba11adc52 it covered 302,780 programs, 291,851 of them the matrices', in 45 minutes on four cpus.
It keeps its per-program results in a `mktemp -d` under `TMPDIR` until it writes `<out>`: clearing `TMPDIR` while it runs loses them.

#### just rule19-test

`bun test tests/harness/`: the tests of the agent-tool extensions kept in the maintainers' records, which a maintainer's checkout links in from outside the repository; without them it runs nothing.

#### just bootstrap

`just bootstrap` (`scripts/bootstrap.py`; docs/selfhosting.md) prints a line a step: wall time, CPU time, peak memory, size and hash. Everything it makes is in target/bootstrap (`out=<dir>` for another).

It copies `std/` and `selfhost/` first, so an edit during the run changes nothing. `target/selfhost/weir`, the last one made, makes `weir1`, and is replaced by the result with its files in it (`weir pack`). With none there, or where that one is too old to make `weir1` (which one line says), the Rust `weir` and clang make `asm1`, of `selfhost/asm.weir`; `asm1` makes the runtime's objects and `asm2`, which makes `weir1`. After `asm1`, `PATH` holds only stand-ins for `clang`, `cc`, `ld` and the like that record their caller and fail.

- `from=<weir>`: `weir1` by that self-hosted `weir`, or exit 2; `rust`: by the Rust one's way, whatever was made last;
- `plain`: builds without `-O`, which leaves the optimiser out of a difference;
- `diverse`: a second first `weir`, `llvm1`, by the Rust `weir` and clang alone, which takes far longer; the `llvm2` it makes must be `weir2`;
- `unchecked`: leaves out `weir2 check selfhost/weir.weir`, the last step;
- `lines`: builds with `-g`, so that a difference names its line; `rust=<weir>`: that Rust `weir`, built already;
- `diff <a> <b>`: compares two programs instead: the first function that differs in more than where things lie, by name, with its instructions (by `objdump`, where there is one).

`weir3` is made on three of the cpus the run may use, or on one where there are no more than four: what a program is made into depends on neither the compiler that made it nor its threads.

Exit 0 when `weir2` and `weir3` are one file and `weir2` accepts its source; 1 when two that must be one file differ; 3 when they do not and `weir2` refuses its source; 2 when a step fails or reaches for a C toolchain. On a difference it also builds each program again, to tell a compiler that differs from run to run, and looks for the smallest program of `examples/` that the two compile differently.

#### just playground

The landing page at its root (`just landing` alone rebuilds it: `index.html` from playground/landing/'s template and sample programs, each sample shown over the footer `tests/examples.rs` holds exact and linked into the playground),
the browser playground under `play/`,
and std's reference (`weir doc --std`, its `style.css` given the site's fonts) under `std/` (the built parts are ignored by git).

- `just playground-serve` on :8000 (no share Worker: Share falls back to links carrying the program);
- `just playground-site` the site as it ships, `playground` plus the engine's brotli-11 copy (`weir.wasm.br`, which `playground` removes, so an old copy never outlives its engine; about 30 s) that the Worker serves in the engine's place;
- `just playground-dev` on :8000 under `wrangler dev` with the Worker and a local D1 database;
- `just playground-engine` the engine alone, `play/weir.wasm`: selfhost/play.weir compiled by selfhost/wasm.weir, with std in its memory (playground/freeze.mjs);
- `just playground-smoke` the engine answers what the native `weir` of selfhost/ prints, command by command (under `WEIR_DEVICE=sim`; an engine trap is a `TRAP <command> <file>: …` line, a file with no answer in `WEIR_SMOKE_LIMIT` seconds a `LATE` one). `WEIR=<weir>` compares with another, `WEIR_SMOKE_JOBS` sets the workers, `WEIR_SMOKE_STEP=<n>` takes every nth file;
- `just playground-test` the page's state, share names and the landing page's build under node (no wasm);
- `just playground-deploy` applies the share database's migrations, uploads `playground-site` to Cloudflare at <https://weir-lang.org> and `www.` (playground/wrangler.jsonc), then prints the engine's encoding and size as a browser gets it (`br` when the copy went out);
  it ships the working tree, so deploy from a clean worktree of a commit.

### Test suites and their environment variables

`just quick`, `just check`, `just handoff` and `just land`'s test binaries run with `XDG_CACHE_HOME` set to the tree's `target/test-cache`, so a gate neither reads nor fills the user's cache (kept checks, runtime objects); a test that starts `weir` for the kept check gives it a cache directory of its own.

| Command | What it does |
|---|---|
| `cargo test` | every suite, in the debug (`dev`/`test`) build, whose one-line rebuild (~185 CPU-s at ae8ecb27c) is the cheapest when a few cases run (`cargo test --test corpus -- <pat>`); its suites take about 5.7× the `gate` build's CPU, so whole suites run as `quick` and `check` run them, `--profile gate` (decision 6901). Corpus and the corpus-wide suites run case-parallel on every core affinity allows, or `WEIR_TEST_JOBS=<n>` workers (`tests/common::par_map`; `RUST_TEST_THREADS` caps only libtest's tests, not the cases inside one) |
| `cargo test --test corpus -- <pat>` | corpus cases whose name contains pat; prints `ok`/`FAIL` per case |
| `cargo test --test std -- <pat>` (also `--test examples`, `--test std_demand`) | case-per-worker harnesses as corpus's: one case per module or program and check (`std/buf.weir (interface)`, `std/option.weir:<line> (doc)` for a doc test, `tests/std/buf_sort.weir (footer)`, `examples/hello.weir (conform)`, `docs/tutorial.md:<line> (outputs)`; std_demand's per load, `tests/std/buf_sort.weir (headers)` or `(bodies)`) and each check over the whole by its name; `--exact <name>` runs one, `--list` lists them |
| `WEIR_CORPUS_DIR=<dir> cargo test --test corpus` | judges the case files of another directory with this tree's binary: a batch of rewrites checked with no per-tree build |
| `WEIR_BLESS=1 cargo test --test spec` | regenerate docs/corpus.md from the case-file headers, and docs/rule-examples.md (`weir explain`'s examples) from tests/surface/reject |
| `WEIR_BLESS=1 cargo test --test floats` | regenerate std/bytes.weir's float-parsing tables (powers of five, the decimal shift table) and tests/std/float_parse.weir's cases from Rust's `str::parse` and ryu's layout (docs/research/float-parse.md); `cargo test --release --test floats -- --ignored` builds the same checker natively and runs `WEIR_FLOAT_CASES` random lines (default 1,000,000) from `WEIR_FLOAT_SEED` (default 2) |
| `WEIR_ALLOW_NO_URING=1 WEIR_ALLOW_NO_TSAN=1 cargo test --test native` | only on a host whose kernel refuses io_uring / whose clang cannot link -fsanitize=thread: those runs skip instead of failing (also `--test rt_dev`) |
| `WEIR_ALLOW_NO_LANDLOCK=1 cargo test --test native` | only on a host whose kernel lacks Landlock ABI 2: the `confine_*` tests of a program holding files skip instead of failing |
| `WEIR_ALLOW_NO_USER_SCOPES=1 cargo test --test native` | only on a host where `systemd-run --user --scope -p MemoryMax=512M true` fails (no user systemd manager, or no `XDG_RUNTIME_DIR` in the environment): the `map::` tests' memory-limited halves skip instead of failing |
| `WEIR_ALLOW_NO_DWARF_TOOLS=1 cargo test --test native` | only on a host with no `llvm-dwarfdump` or no `addr2line` (binutils' or `llvm-addr2line`), each looked up beside the suite's clang (its directory, `<tool>-<N>` for a `clang-<N>`) and on `PATH`: `debug::inlined_into_main_keeps_its_lines` skips reading the built binary's line table instead of failing |
| `WEIR_ALLOW_NO_PERF=1 cargo test --test cli` | only on a host whose kernel refuses a hardware instruction counter (`perf_event_open`: no PMU in a VM, as on GitHub's runners, whose `just quick` sets it; `kernel.perf_event_paranoid` above 2): the cost tests (`tests/cli/cost.rs`) skip instead of failing; to see the refusal on a host with a counter, run the test binary under `systemd-run --user --pipe --wait --same-dir -p SystemCallFilter=~perf_event_open -p SystemCallErrorNumber=EPERM` |
| `cargo test --release --test generate` | 6000 seeds, each a full and an I/O-mode program; `WEIR_GEN_N=<n>` `WEIR_GEN_START=<s>`, `WEIR_GEN_SEED=<s>` for one seed, `WEIR_GEN_IO=0\|only` |
| `cargo test --test rust_oracle` | Rust's borrow-checker and Miri tests translated (tests/rust-oracle/, docs/research/rust-oracle.md): `scripts/rust_oracle.py check` classes each file (AGREE-REJECT, ADMITS-MORE, PRECISION, HOLE, MONITOR-GAP, …) from `weir check` and the monitors against Rust's verdict, exit 1 on a class or rule set moved from `expected.tsv` (`MOVED`) or a file unparsed or headerless (`BROKEN`); `run` prints the table, `bless` rewrites it, `triage <rust> <out>` is the mechanical skip pass; `--weir`, `--jobs` (the test passes `WEIR_TEST_JOBS`) |

The full mode's per-hole line counts each `HOLES` production's programs as drawn/accepted/refused-by-own-rule/refused-elsewhere/unsound (own: refused by the production's subject rules alone, one reported inside what it wrote);
any sweep fails on a production drawn into 150 programs or more with none accepted or refused by its own rules alone (`generate: holes that exercised nothing`), which `just deep`'s 100 000-program sweep judges for every production and `just check`'s 6000 for those weighted about 370 or more.
Generator failures are minimised (Hegel choice-sequence shrinking, then the mutation fuzzer's AST reductions, `mutator::minimise`; `WEIR_GEN_SHRINK` candidates, default 100000; `WEIR_GEN_SHRINK_SECS`, default 30, 0 disables) into `target/generate-failures/<seed>.w` (`<seed>.orig.w` as generated).
`WEIR_GEN_HEGEL=1` lets Hegel generate `HEGEL_TEST_CASES` programs (`target/generate-failures/hegel-db` replays the last failure); `WEIR_GEN_BYTES=<file>` replays and shrinks a fuzzer input.
`hegeltest` is pinned exactly because the sweep→Hegel hand-off writes Hegel's database format.

### Fuzzing

| Recipe | What it does |
|---|---|
| `just fuzz <target> [secs] [jobs]` | AFL campaign of one target (full, io, kernel, full-accepted, io-accepted, kernel-accepted, weir, w) on jobs cores (default all) for secs (default 0: until interrupted); findings in target/afl/<target>/out/*/crashes |
| `just fuzz-smoke [secs]` | every AFL target for secs (default 60) side by side; fails on a crash, a target that ran nothing, or a hang that still exceeds 10 s replayed alone on the uninstrumented build (`fuzz/afl.sh replay <target> <file>…`); every hang is listed; `WEIR_ALLOW_NO_AFL=1` skips it without cargo-afl |
| `just mutate [secs]` | mutation fuzzer ([below](#just-mutate)) |
| `just broken-loans [flags]` | a broken loan in every function of std/ and selfhost/, held to both checkers (`scripts/broken_loans.py`; `--files <glob>…` for some, `--alone <n>` of each file one at a time too); a step of `just deep` |
| `just mutate-carriers [secs]`, `just self-fuzz [secs] [flags]` | the carriers of the Rust checker and of the one written in Weir, an hour by default ([below](#carriers)) |
| `just mutate-set [n] [seed]` | `just check`'s fixed mutant set: mutants 0..n (default 130000) of seed (default 1) in release, about 7 min on 20 cores; exported `WEIR_MUT_SEED`/`WEIR_MUT_SECS` do not reach it (decision 3280). Workers are processes (`WEIR_MUT_JOBS`; by default one per core, as many as free memory holds at 1.5 GiB each); each is replaced once it holds more than 1 GiB after a mutant, so 20 workers peak at 19 GiB (decision 6640). Its last line is the run's "Fuzzer exposure" row, as `mutate`'s |

#### just mutate

Secs of release (default 30), 0 = debug smoke;
`WEIR_MUT_SEED`, `WEIR_MUT_OPS=<op,…>`, `WEIR_MUT_ONLY=<seed substring,…>`, `WEIR_MUT_REPLAY=<i>`, `WEIR_MUT_KEEP=1`.
Its last line is the run's row of docs/metrics.md's "Fuzzer exposure" table (`python3 scripts/metrics.py --fuzz-row -`, which passes the run's output through: commit, seed, mutants, accepted, findings, and the findings per accepted mutant, or with none their 95% upper bound 3/accepted);
`--fuzz-row '<mutate: … line>' [--commit c] [--seed s]` formats a past run's line, `--fuzz-header` the table's header;
a run with no summary line (a replay) gets no row.

#### Carriers

Four operators of both fuzzers (tests/mutator/carry.rs, selfhost/fuzz/carry.weir). `carry-local` and `carry-param` put what a local or a parameter names in a struct, a tuple, an array, a slice, a `Buf`, an `Option`, a `Box`, an `Rc` or a `Mutex`, by value or by `&mut`, have a generic function answer it, or have a callback's caller, a lock or a clause lend it to the rest of the block; every use reads it there.
`carry-code` has other code run a statement, or a block from there on: a closure, a callback (`F: Fn()` or `fn()`), a lock, a clause, a `drop`, a task, or a function that is handed what the statement uses, as it is or one borrow deeper, and does it itself, in a `drop` of its own or in a task that it leaves; any but a task may run beside a task that reads the place written.
`carry-over` puts a call of a method that a trait provides in the place of a statement, or before it, at a type that holds nothing, a borrow, an `Atomic`, a `Mutex` or an owner: the impl's own method does the statement, or keeps what it is handed in its type, where it is read after the statement; the code itself, a generic function or another provided method calls it.
They start from the reject cases that stop when run unchecked, so a mutant that a checker accepts and that still stops is a finding; one walk in seven of the checker written in Weir starts from an accept case, beside whose statements a task is a race.
`just mutate-carriers [secs]` runs them against the Rust checker (findings in target/mutate-failures/), `just self-fuzz [secs] [flags]` against the one written in Weir (each finding printed, made short; `--first <n>` for other programs, `--show <n>` for one, `--every` for each finding as it stands, `target/self-fuzz/fuzz --help` for the rest). A program that halts the second fuzzer itself is printed and counted (`halted by 1: [<n>]`), and the run goes on.
Each ends with `carriers: <mutants>, <findings>, <classes>`, a class being a seed and a monitor: over an hour on 8 threads it is the measure of how near a checker is to no holes, and `just background` puts the line of five minutes of each in its report.
`just mutate <secs>` draws them among its other operators. The sets that are the same every run, the smoke and `mutate-set`, leave them out until an hour finds nothing in either checker (`FIXED_SETS_CARRY` in tests/mutate.rs).

### The Lean model

`weir kernel file.w` prints what the model reads.
`kw --excl-inv` prints `excl:`, each reading of the machine invariant `ExclInv` and then frozen-referent's and `noalias`'s first noted hits, each `ok` or `<step>@<line>`, and `excl-gate:`, the gating readings alone (model/KW/ExclRun.lean, decision 8489).
`just model` builds every library, proofs included, and fails on any Lean warning (`lake build --wfail`; Lake replays a cached module's warnings, so they count without a rebuild).
`just model-diff` compares model and weir over the corpus and the surface suite (`tests/surface/{accept,reject}/*.weir`, named `surface/<dir>/<file>` in its report, decision 9885), and fails when a case of the pinned fragment `model/inside.txt` leaves it (`MODEL_DIFF_PIN=1 just model-diff` re-pins).
It has no list of known disagreements: any one fails it, so an accept case the model rejects does not enter the corpus (decision 12886). One case is judged without building the model in this tree by `model/judge.sh`'s `judge_one` with `$weir`, `$kw` (another tree's `model/.lake/build/bin/kw`) and `$jobs` set.
Cost at cc0f4302b on 2 threads (`MODEL_DIFF_JOBS=2`, `kw` and weir already built): corpus alone 6,808 programs, 1,462 inside, 180 s wall, 1,591 s CPU; with the surface suite 8,626 programs, 1,788 inside, 589 s wall, 6,602 s CPU (CPU above twice the wall: `weir` and `kw` children are not all held to the `taskset` cpus [INFERENCE]).
One program needs about 15.5 GiB: `weir kernel` of tests/surface/accept/A-match-shared-default.weir peaks at 16,267,428 KiB resident, so `just model-diff` does not run under a 12 GB memory cap.
It and `just model-matrices-diff` also fail on a program `KW.check` accepts on whose default path a gating reading of the machine invariant `ExclInv` fails (`kw --excl-inv`, model/KW/ExclRun.lean: `use-shared` and `use-excl`, the list `Reading.gates` holds), printing the program, the reading and its `<step>@<line>` (decision 8489).
A line `excl at use: <n> accepted programs, <k> failing a gating reading (…)` and one per reading (gates or reports; the accepted and rejected programs it fails on; against the default path's first frozen-referent or `noalias` hit) summarise every reading; the eager ones and `use-rel` report only (decision 8490).
`model/excl-gate-test.sh`, run by `just model-diff` after the comparison, plants a failing reading through `kw`'s test switch `KW_EXCL_PLANT=<reading>` (that reading fails at step 0) on one accepted case and checks the gate names it.
`just certify <file>` (model/certify.sh) asks whether the proved checker certifies a program never stuck: it builds the release `weir` and `kw`, runs `weir kernel <file>` into `kw --certify`, and prints one line, `certified: <W₂|W₃|W₄> (<theorem>)` or `not certified: <first reason>` (`outside Kernel W: …` when `weir kernel` refuses it, `outside …: <the first conjunct of W4.inW4 it fails>`, or `in <fragment>, check₂ rejects <the first unit check₂ fails>`).
A certified program is never stuck by `certify_sound` (model/KW/Soundness/Certify.lean) alone: `check₂` validates the certificate `KW.check`'s bounds propose, so neither `weir check` nor `KW.check` is trusted (nor is the program's verdict from them read); what is trusted is docs/research/certify.md's.
Exit 0 certified, 1 not certified, 2 on a setup failure (no Lean, a build, a file `weir kernel` cannot read). `model/certify-test.sh`, run by `just model-diff`, pins five corpus cases' lines; with no Lean toolchain it fails unless `WEIR_ALLOW_NO_LEAN=1`.
`just model-gen-diff [n] [start]` compares over generated programs (`WEIR_GEN_DUMP=<dir>` dumps them), `just model-frag-diff [n] [start]` over the fragment generator's (`WEIR_GEN_FRAGMENT=1`).

`just model-matrices-diff [name…]` (`model/matrices-diff.sh`) judges the route matrices' programs (`scripts/matrices.py emit`, every matrix or those named, which fails on a program `weir check` cannot parse) as `model-diff` judges a corpus case: each program `weir kernel` exports is compared on verdict, (rule, line) set, run (`kw`'s run against weir's unchecked one: the first monitor `weir explore --unchecked --max-paths 1024` fires, else `weir run --unchecked`'s outcome;
whole where both checks accept, by category elsewhere;
not compared where weir's fires `noalias`, which the model does not have, as in `model-diff`), a stuck run of a program `kw` or check₂ accepts, and the walk.
A program `weir kernel` alone cannot parse is counted, not compared.
`model/matrix-disagreements.txt` pins the known disagreements, `matrix program aspect class decision` a row, its header listing the classes: one it does not list fails the run, and so does a listed one that no longer occurs or a row of class `unclassified`; `MODEL_MATRICES_PIN=1` rewrites the list from the run, keeping each surviving row's class and writing new ones `unclassified`.
Every judged program's record goes to `target/model-matrices/records.txt` (with each program's `excl` and `excl-gate` readings); last line `model-matrices-diff: ok` or `model-matrices-diff: FAILED (… new, … stale, … unclassified, … failing a gating reading of ExclInv)`.
`MODEL_MATRICES_JOBS` (default the cpus it may run on).
`just deep` runs it whole: 177,312 programs, 5,833 inside, 3,476 CPU-s at d5e0d3018 (decision 8160); 4,496 CPU-s at e671e2cb0 on 8 cpus, 199 of them the readings of `ExclInv`;
`just check` does not, since a sample under a CPU-minute holds about 100 programs inside.

`just model-mutants [file] [jobs]` (`model/mutants.py`) is the mutation pass over the model's own checks: each mutant makes one `viol` of `KW/Semantics.lean` (`file=check`: one `err`/`errMsg` of `KW/Check.lean`; `both`) a no-op in a reflinked copy of `model/` under `TMPDIR`, rebuilds `kw` there (the checkers and the semantics only, not the proofs), and reruns it, checked and `--unchecked`, over every case of `model/inside.txt`.
Those calls are its only mutation sites, so a check written without one (a filter) has no mutant; and a case a branch adds kills nothing until `MODEL_DIFF_PIN=1 just model-diff` pins it in `model/inside.txt`.
A mutant is `killed` when some case's output moves, `unviable` when it does not build, and `survived` otherwise: a stuck state or diagnostic no fragment case observes, so the soundness theorems' meaning there rests on nothing `model-diff` compares, or one a later check reports with the same output (the pass cannot tell these apart; the case that reaches it says which).
Each survivor gets a fragment case that reaches it, or its reason in decisions.md.
Lake's artifact cache keeps every mutant's modules, so a rerun (`--only <line,…>`) costs seconds a mutant where the first run costs about 30.
One line per mutant, then per-file totals; exit 1 when one survives, 2 on a setup failure (no release `weir`, a model that does not build, a case `weir kernel` refuses).

### Tooling

`weir check --explain`, `weir run --trace-steps/--coins/--unchecked`, `src/print.rs`; Hegel (`hegeltest`, the only dependency, dev-only, pinned exactly) drives law tests and shrinking; `fuzz/` holds the AFL targets (the generator's three modes, program text); `tests/mutate.rs` is the program-mutation fuzzer; mutants run per work package (`just deep`).
How to use them on a finding: docs/debugging.md.
Build with `RUSTC_WRAPPER=` when comparing builds (the `kache` wrapper has served stale artifacts); `release` is the edit-loop build, never incremental (decision 3859); measure weir's own speed with `cargo build --profile measure` (`target/measure/weir`: ThinLTO, one codegen unit, no incremental; the build a release ships), which `just metrics --compile` uses. A number taken before decision 10447 was taken with rustc's default codegen units and reads 1.6% to 6.7% higher.
