<img src="docs/logo.svg" alt="" width="140">

# Weir

## LLM notice

Pretty much everything in this repo was and will likely continue to be written by an LLM. If this offends, close the tab and move on.

The following overview section of the README is written by a human.

## Overview

This language is an experiment I've been working on that started when I wanted to prove to myself and my compiler-loving friends what could be achieved using LLMs on a Friday afternoon. A side goal is just for me to learn how to better use these tools to develop quality software at high throughput.

I do not really have prior experience writing a programming language or a compiler. The design was shaped from my original prompt about researching what a Rust 2.0 could look like given the pain points people have been experiencing writing and maintaining Rust software over the years. I also hinted at an effect system where memory itself is an effect. From there followed multiple long-running sessions (~12h to 1 day each on my own desktop computer), all initiated by me with a direction and a task list, that led to what is presented here today. All of this obviously builds on the shoulders of giants who freely distributed their work. I have no idea about the future of this language, but for now this is my AI psychosis project and I like what I've been able to achieve. As Graydon Hoare said in the [ignorance caveat](https://github.com/graydon/millipede/blob/main/README.md#ignorance-caveat) of his recent Millipede release, I couldn't have written this myself given years of full-time work.

Thank you to [@antoyo](https://github.com/antoyo), [@FrankBro](https://github.com/FrankBro) and [@lorlouis](https://github.com/lorlouis) for helping shape the design with their experience through our everyday banter.

## What Weir is

**A systems language where a function's signature bounds every effect its code may perform, and the caller decides how each one gets done.**

Allocating, blocking, suspending, spawning a thread, touching the network or the disk, reading the clock, throwing, panicking: each is an *effect*, listed in the function's type. The code that calls the function installs a *handler* that decides what each operation means. Values can be *linear*: a transaction must be committed or rolled back on every path, through errors, panics and task cancellation, or the program does not compile. There is no garbage collector, no scheduler or allocator the program did not install, and no `async` keyword. Each handler compiles, according to its control kind, to a direct call, an early return or a state machine.

What that gets you:

- **One server source, three runtimes.** The same code runs on blocking OS threads, on io_uring, or in a simulated network that `weir explore` searches, fewest faults first, for the history that breaks it, and then replays that history exactly. No `cfg`, no mock crate, no simulation build: only the handler differs. The idea is FoundationDB's and TigerBeetle's deterministic simulation; here it needs no discipline from the code under test, because the code never had ambient I/O to begin with.
- **Functions that survive a crash.** `with Durable::<Shop> { checkout(order) }` journals every answer of `Shop`; the next run replays those answers rather than repeating the work. The workflow's row rules out direct clock, random, file and network access. `Durable` is one std handler generic over the effect it handles, and `weir explore` crashes the simulated disk to test recovery.
- **Forgotten cleanup is a compile error**, and so is a linear value left live at an `await` that might never return.
- **Real-time code checked not to allocate, lock or block.** The checker verifies it, nobody has to remember it.
- **Dependencies with effect ceilings.** If a new commit of a dependency starts allocating, panicking or reaching the network, your build fails and the error names the function.
- **Native code in C's and Rust's range.** An HTTP server on io_uring is level with a hand-written C liburing server and 1.0–1.3× a hand-written tokio one, depending on the load; an iterator chain inlines to about 0.9× the cycles of Rust's. The HTTP server builds in 0.6 s into a 204 KB binary. "Numbers" below has the tables, the unfavourable rows included.

This repository holds the whole language: the checker, a reference interpreter whose run-time monitors are the checker's oracle, the native compiler (LLVM via clang), the standard library, a language server and formatter, a browser playground, and a Lean 4 model in which part of the checker is proved sound.

## Install

From source; tagged releases also attach Linux binaries for x86_64 and aarch64 (glibc 2.34 or newer) and experimental binaries for Intel and Apple Silicon Macs (macOS 13 or newer).

```sh
git clone https://github.com/weir-lang/weir && cd weir
cargo install --path .
# or, without a checkout:
cargo install --git https://github.com/weir-lang/weir weir
```

Requirements:

- **Rust** 1.98 or newer. The repository pins a nightly in `rust-toolchain.toml` for its test tooling only, which rustup fetches inside a checkout; the crate uses no unstable feature and has no dependencies outside its tests.
- **clang 23.1 or newer**, for `weir build` only (`WEIR_CLANG` names another). `weir build` refuses an older one: `carryless_mul` lowers to `@llvm.clmul`, which LLVM 23 introduced (and binaries built by clang 21 print different values from the interpreter in two of the native suite's float tests), and LLVM 23.1's inliner keeps an `#[inline(always)]` call across a CPU-feature difference, which a 23.0 trunk build may not. Distributions that ship an older clang have 23 and later at [apt.llvm.org](https://apt.llvm.org).
- **Linux or macOS 13+ (Intel or Apple Silicon)**, for native binaries. Linux uses io_uring with an epoll fallback. The experimental macOS backend uses kqueue. `weir check`, `run`, `explore`, `test`, `fmt` and `lsp` need no clang.

### macOS

Choose `x86_64-apple-darwin` for Intel or `aarch64-apple-darwin` for Apple Silicon. `weir build` targets the architecture of the Weir executable. The release binaries are not notarized. If macOS blocks the downloaded executable, build Weir from source with the Cargo command above.

Install the Xcode Command Line Tools (`xcode-select --install`) for the SDK and linker. For native builds use upstream LLVM, not Apple's separately numbered clang. Choose one installation:

**Intel** — use [micromamba](https://mamba.readthedocs.io/en/latest/installation/micromamba-installation.html) for a prebuilt compiler from conda-forge. Homebrew would build LLVM from source.

```sh
micromamba create -y -p "$HOME/weir-llvm" -c conda-forge --override-channels 'clang-23>=23.1' 'llvm-tools=23'
export WEIR_CLANG="$HOME/weir-llvm/bin/clang-23"
```

**Apple Silicon** — use Homebrew:

```sh
brew install llvm
export WEIR_CLANG="$(brew --prefix llvm)/bin/clang"
```

**Both** — select the SDK and try a native build:

```sh
export SDKROOT="$(xcrun --sdk macosx --show-sdk-path)"
"$WEIR_CLANG" --version   # LLVM 23.1 or newer
weir build -O examples/hello.weir -o hello && ./hello
```

`--confine` and host file snapshots (`Dir::map`) require Linux facilities. Use ordinary file reads on macOS. The simulator still supports snapshots.

## Try it

[`examples/hello.weir`](examples/hello.weir):

```rust examples/hello.weir
fn main() with Stdout {
    Stdout.write("Hello, world!\n")
}
```

```sh
weir run examples/hello.weir                          # check, then interpret
weir build examples/hello.weir -o hello && ./hello    # a native binary
weir check examples/bugs/01_leaked_transaction.weir   # a leaked transaction, rejected with its rule
weir run --unchecked examples/bugs/01_leaked_transaction.weir   # skip the checker: the run-time monitor catches the leak
weir explore examples/forkjoin.weir                   # every scheduler path, each outcome counted
weir explore --stop-on-failure examples/bank/search.weir      # search a simulated network for the history that breaks a bank
weir explore --stop-on-failure examples/kvstore/search.weir   # search a simulated disk for the crash that loses a write
weir build -O examples/http/evented.weir -o server && ./server 8080 &   # an HTTP server on io_uring
curl localhost:8080/                                  # hello, weir
weir build -O examples/wc.weir -o wc && ./wc README.md         # a Unix tool: arguments, stdin, exit status
weir test examples/echo.weir                          # its #[test] functions
weir fmt --write examples/hello.weir                  # canonical layout
weir doc --std --out std-ref                          # std's API reference: std-ref/index.html, or Markdown
weir --help                                           # every command; `weir <command> --help` for one
```

[examples/README.md](examples/README.md) is the examples as a learning path, [docs/tutorial.md](docs/tutorial.md) teaches the language, and [docs/commands.md](docs/commands.md) has every command, flag and exit code. A program is only handed what its `main` asks for: `wc` can read beneath the directory it runs in and nowhere else, and says so when given `/etc/hostname`.

## Why

Infrastructure software runs for far longer than it takes to write. Much of what made languages pleasant to write shifted cost from the author to whoever runs the result: a collector's pauses, exceptions no signature mentions, green threads behind a scheduler nobody sees, a network round trip dressed up as a function call, an allocator any line can reach. Each one saves effort at the keyboard and shows up later as behaviour in production, and each leaks into every layer built on top of it. Rust chose the artifact over the author. Weir goes further in the same direction: what Rust still leaves implicit, Weir puts in the type.

|Implicit in most languages|In Weir|
|---|---|
|a call that may allocate, block or reach the network|in its row, `with Alloc` or `with Net`; code without them cannot do it|
|an exception|`Throw<E>` in the row; the caller's handler decides what it becomes|
|a panic|the `Panic` effect: code without it cannot panic, and the checker discharges the bounds and overflow checks it can prove|
|the async runtime|a handler the caller installs; no `async`, no second function colour|
|cancelling a task|an abort edge the checker follows like any other; cleanup itself cannot be cancelled|
|cleanup someone forgot|linear types: consumed on every path, or the program is rejected|
|a global allocator, clock, RNG, filesystem or environment|none exists; each is a capability `main` receives and hands down|
|integer overflow|traps in every build profile; `+%` wraps and `+\|` saturates. A build profile never changes what an operation means|
|what a dependency's upgrade starts doing|an effect ceiling on its `dep` line, checked against the interface it commits|

Who writes the code matters too. Generating code is now cheap and reading it is not. More and more of an infrastructure codebase comes from dependencies, colleagues and models, and nobody has read every line of it. A reviewer cannot hold all of it in their head, so the checker has to. A signature bounds what the code behind it may do. A manifest bounds what a dependency may do. Every rejection names the rule it broke and the fact it is missing, so a person or a model can fix the code from the message alone.

## A tour

Each program below is an excerpt of the file its caption names, and each output is what `weir run` prints for that file; `tests/examples.rs` fails when either one drifts. Line numbers in an error are the file's. Weir has no ambient stdout, so the examples use `event(…)`, which appends to the run's *trace* that `weir run` prints after the result.

### The signature is the contract

[`tests/readme/effects.weir`](tests/readme/effects.weir):

```rust tests/readme/effects.weir
effect Log {
    fn log(m: Str);
}

enum ConfigError: copy {
    Missing,
}

// `port` may log and may throw a `ConfigError`. Nothing else: no allocation, no I/O, no panic.
fn port(setting: Option<Int>) -> Int with Log, Throw<ConfigError> {
    let Some(p) = setting else {
        log("no port set");
        throw(Missing)
    };
    p
}

handler Trace for Log {
    fn log(m: Str) {
        event(m)
    }
}

handler Default(port: Int) for Throw<ConfigError> -> Int {
    fn throw(_e: ConfigError) {
        self.port
    }
}

fn main() -> Int {
    with Trace;
    with Default(8080);
    port(None)
}
```

```text
outcome: value 8080
trace: no port set
```

The row `with Log, Throw<ConfigError>` lists everything `port` may do, and the checker holds it to that: `port` cannot allocate, open a socket, or even perform arithmetic that might overflow, because it has no `Panic`. `with H;` installs a handler for the rest of the block, and `with H { … }` for a block of its own. Each operation there binds lexically to the innermost handler of its effect, so no stack is searched at run time. `Default` turns the throw into a value. `main` handles both effects, so its own row is empty, and an empty row is checked, not assumed.

### Linear types

[`tests/readme/linear.weir`](tests/readme/linear.weir):

```rust tests/readme/linear.weir
#[on_abort = rollback]
struct Tx: linear {}

fn pay(amount: Int) {
    with Declined;
    let tx = begin();
    charge(amount);
    commit(tx)
}

fn main() {
    pay(5);
    pay(500);
}
```

```text
outcome: value ()
trace: begin, commit, begin, rollback, declined
```

A `linear` type has no destructor to fall back on: every value of it must be consumed, on every path. `commit` and `rollback` consume a `Tx`. `charge` may throw, which makes its call an *abort edge*. `#[on_abort = rollback]` names the type's canonical abort consumer, so when the call aborts `rollback` runs on the open transaction, as a destructor would; on the normal path the program must still choose `commit` or `rollback`. Here are the two mistakes the checker exists for, on a `Tx` without the attribute:

[`tests/readme/linear_leak.weir`](tests/readme/linear_leak.weir):

```rust tests/readme/linear_leak.weir
fn pay(amount: Int) {
    with Declined;
    let tx = begin();
    charge(amount);
    commit(tx)
}

fn refund(amount: Int) {
    let tx = begin();
    if amount > 0 { commit(tx) }
}
```

```text
error[R-Edge]: `charge` may abort, and linear value `tx: Tx` is live and unguarded
 --> tests/readme/linear_leak.weir:7:5
  |
7 |     charge(amount);
  |     ^^^^^^^^^^^^^^

error[R-Linear]: `tx: Tx` is consumed on only one of the paths that join here
  --> tests/readme/linear_leak.weir:13:5
   |
13 |     if amount > 0 { commit(tx) }
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
note: `tx` is bound here
  --> tests/readme/linear_leak.weir:12:5
   |
12 |     let tx = begin();
   |     ^^^^^^^^^^^^^^^^^
```

`weir check --format json` and the language server attach a fix to the first error, `on_abort { discard tx }`, offered as a suggestion rather than applied automatically because it chooses a cleanup policy; `#[on_abort = rollback]` on `Tx` chooses one once, for every abort.

R-Edge covers every way control can leave a block: a `throw`, a panic that unwinds, and a task cancelled while it waits, because a cancellable wait is an abort edge too. Cancellation safety is a checked property: a value that must be dealt with cannot be live and unguarded at a suspension that might never resume. Cleanup itself cannot be cancelled. Destructors and `on_abort` blocks may suspend only where no cancellation can reach them, which is what lets std's `Socket` close its descriptor through the async runtime while a cancelled connection unwinds (async drop).

Most types are not linear. A type is *destructible* by default: its destructor runs on every path that does not halt the process, unwinding included. `: copy` makes a type bitwise-copyable, `: forget` lets its values be leaked on purpose, and `: linear` turns implicit destruction off. In Rust, `mem::forget` is safe, so Rust cannot promise that a destructor runs. Weir promises it for every value an `Rc` or `Arc` cycle does not hold, and such a cycle cannot hold a borrow, a linear value or a region; scoped tasks and in-place joins depend on that promise.

### One service, three runtimes, one bug found

`examples/bank/bank.weir` is a deposit service and its client. `serve` and `client` are declared `with Net` and nothing else: no `async`, no executor type parameter, no runtime crate. The handler a `main` installs decides which runtime runs them. `std::net::Blocking` answers each `Net` operation with a blocking system call on a pool of OS threads. Its arguments are the table its tasks wait in and its stop flag:

[`examples/bank/threads.weir`](examples/bank/threads.weir):

```rust examples/bank/threads.weir
    with Blocking(slots(), atomic(false)) { spawn(|| -> Unit { start(PORT) }) };
```

`std::net::Evented` submits each operation to io_uring or epoll on Linux, or kqueue on macOS, and parks the task until the operation completes. Under it, `serve` is compiled to a step function over a frame, which the reactor calls again on each completion. The `2` is its worker count:

[`examples/bank/io_uring.weir`](examples/bank/io_uring.weir):

```rust examples/bank/io_uring.weir
    with Evented(slots(), 2, atomic(false)) { spawn(|| -> Unit { start(PORT) }) };
```

Both end with `trace: balance 5` under `weir run`, and so does each built with `weir build -O` when asked for its report (`WEIR_RT=--report ./bank`; a native binary prints only what the program writes otherwise). The third runtime is a test. `session` runs the same `serve` and `client` inside `std::sim::net_world`, a simulated network in which every draw is a choice point: a failed send, a short read, which completion lands first. Each draw has a common answer and a rare one, and this test allows at most two rare answers per history:

[`examples/bank/search.weir`](examples/bank/search.weir):

```rust examples/bank/search.weir
fn main() -> Int with Alloc, Loopback, Panic {
    let b = session(Draws::Search(2));
    if b != 5 && b != -1 {
        Panic.panic("the balance is wrong: a deposit was lost or applied twice")
    };
    b
}
```

```text
outcome: value 5
trace:
```

`weir run` takes the common answer of every draw, and the balance comes out right. `weir explore --stop-on-failure` runs every history with at most two rare answers, those with fewer first, and stops at the first one that breaks the invariant:

```console
$ weir explore --stop-on-failure examples/bank/search.weir
paths: 341 (stopped at failure), inconclusive: 0
coin: 7,13
rare arms: 2
  #7 fault: send failed (ECONNRESET) at examples/bank/bank.weir:15:15 in bank::send_all ← bank::serve (examples/bank/bank.weir:72:32) ← task (examples/bank/search.weir:15:26)
  #13 fault: send short: 1 of 4 bytes at examples/bank/bank.weir:15:15 in bank::send_all ← bank::call (examples/bank/bank.weir:88:8) ← bank::retry (examples/bank/bank.weir:98:15) ← bank::deposit (examples/bank/bank.weir:107:5) ← bank::client (examples/bank/bank.weir:119:13) ← closure (examples/bank/search.weir:16:17)
outcome: halt "the balance is wrong: a deposit was lost or applied twice" at 27:9
trace: retry, fatal:the balance is wrong: a deposit was lost or applied twice
```

Those two faults are the smallest set that produces the bug: the server's reply is lost, the client retries, and the retry arrives in pieces, down the one code path that forgot the duplicate check. `weir run --coins 7,13` replays the failing history exactly, and so does the native binary (`WEIR_RT='--report --coins 7,13' ./search`). With the check restored, `Search(2)` passes all 1,060 histories. A seed sweep cannot give that bound: built natively, the first seed to hit this bug is 439. 

The disk is searched the same way. `std::sim::disk_world` crashes the machine between file operations and loses, tears or keeps each write that no `sync` made durable. For `examples/kvstore`, a key-value store that commits a record before the record is durable, the search finds the crash that corrupts it in 17 paths. 

Tutorial lessons 25 and 26 walk through both, and [docs/systems.md](docs/systems.md) §21 has the design. `examples/http` is an HTTP/1.1 server written the same way; its numbers are below.

### Code that survives a crash

[`examples/durable/checkout.weir`](examples/durable/checkout.weir):

```rust examples/durable/checkout.weir
pub effect Shop default portable migrates cross {
    // Holds the goods of `order`: a reservation number.
    once fn reserve(order: Int) -> Int;
    // Charges `cents` to `card`: a receipt number, or a `Retry` when the payment service could not
    // be reached, which settles no step: the charge runs again, and a replay answers it again.
    once fn charge(card: Int, cents: Int) -> Result<Int, Retry<ErrorKind>>;
    // Ships what `reservation` holds, paid by `receipt`.
    once fn ship(reservation: Int, receipt: Int);
}

// Waits `d` nanoseconds before the workflow tries again. It answers nothing, so the workflow
// learns nothing from waiting, and it is no op of `Shop`: nothing journals it.
pub effect Backoff default portable migrates cross {
    once fn wait(d: Int);
}

// The workflow: its receipt, or -1 when three tries could not reach the payment service. Run
// it again later and it charges where it stopped: refused tries alone settle no step.
pub fn checkout(order: Int) -> Int with Shop, Backoff {
    let held = reserve(order);
    let Some(receipt) = charged(4242, 1999) else { return -1 };
    ship(held, receipt);
    receipt
}
```

`checkout`'s row says it reaches `Shop` and `Backoff`, whose one operation answers nothing, and nothing else: no clock, no random number, no file. So everything it sees between two `Shop` operations is a `Shop` answer, and a run given the same order and the same answers takes the same path. Durable-execution engines (Temporal, Restate, DBOS) ask their users to keep that promise by discipline and catch a broken one at run time; here the row rules out the usual ways to break it, though not every one: a workflow must still not branch on state another task can change. That makes crash recovery a library handler, and `std::durable` writes it once for *every* effect:

[`std/durable.weir`](std/durable.weir):

```rust std/durable.weir
pub handler Durable<E: effect>: shared strict cross for E with
    E portable,
    Journal,
    Alloc portable,
    Panic portable,
{
    fn _<A: Encode + portable + drops {Alloc}, R: Encode + Decode + portable + drops {Alloc}>(
        op: Op,
        args: A,
    ) -> R {
        let a = to_bytes(&args);
        match replay(op, a.as_bytes()) {
            // A `match`: std calls no `Result::expect`, which is behind a lazy `use` line.
            Some(b) => match from_bytes::<R>(b.as_bytes()) {
                Ok(r) => r,
                Err(_) => Panic.panic("durable: the journal holds an answer this op cannot decode"),
            },
            None => {
                let r = E.forward(args);
                let out = to_bytes(&r);
                if holds_retry(&r) {
                    unsettled(op, a.as_bytes(), out.as_bytes())
                } else {
                    record(op, a.as_bytes(), out.as_bytes())
                };
                r
            },
        }
    }
}
```

`handler Durable<E: effect>` is generic over the effect it handles: its one clause, `_`, stands for every operation of `E`, checked once, and `E.forward(args)` performs the operation at the next handler out. Installed as `with Durable::<Shop> { checkout(17) }` inside a journal, it answers each operation the journal holds from the journal and journals, synced, every answer it had to ask for. One holding a `Retry` settles nothing: the next try, in this run or the next, is the same step under the same key, and when the charge is taken its record holds the refused answers ahead of the receipt, so a replay answers each try as it was answered. Kill the process anywhere and run it again: it reaches where it died with every journaled operation performed once.

```console
$ weir build -O examples/durable/threads.weir -o checkout
$ ./checkout crash
reserved order 17: reservation 500
charged card 4242 1999 cents: receipt 1001
power cut
halt "abort"
$ ./checkout
shipped reservation 500 on receipt 1001
```

The second run replays the reservation and the charge from order 17's journal without reaching the payment service, and performs only the shipment.

One operation can still run twice: the one in flight when the machine died, performed but not yet journaled. `weir explore` finds it on lesson 26's disk, which crashes after any operation that changed it and loses, tears or keeps what was not synced:

```console
$ weir explore --stop-on-failure examples/durable/search.weir
paths: 10 (stopped at failure), inconclusive: 0
coin: 8
rare arms: 1
  #8 crash: the machine crashed before write_at
outcome: halt "the card was charged twice" at 14:38
trace: boot, boot, fatal:the card was charged twice
```

The charge happened, then the machine crashed before writing its record, so the next boot charged again. No journal can know whether an operation in flight happened; it can name it. `Journal.key()` pairs the application's stable workflow ID with the operation's index, so step 1 of order 17 and step 1 of order 18 are distinct. A payment service that honours that idempotency key charges once: with that, all 193 histories pass ([`examples/durable/keyed.weir`](examples/durable/keyed.weir)). The search also caught the first version of the journal itself, which never synced the directory after creating its file, so one crash took the whole journal back. Tutorial lesson 27 walks through it, and [docs/systems.md](docs/systems.md) §24 has the design.

### Real-time code that cannot allocate

[`tests/readme/realtime.weir`](tests/readme/realtime.weir):

```rust tests/readme/realtime.weir
use std::alloc::{FixedBuffer};

struct Voice {
    pitch: Int,
}

// No heap, no lock, no blocking call: `realtime` limits everything `start` does.
fn start(scratch: &mut [u8]) -> Int within realtime with Process {
    with pool = FixedBuffer(scratch, 0);
    let v = new[pool] Voice { pitch: 440 };
    v.pitch
}

fn main() -> Int with Process {
    let scratch = [0u8; 64];
    start(&mut scratch)
}
```

```text
outcome: value 440
trace:
```

`realtime` is the prelude's limit `ground { halt } edges { A }`: no heap, no blocking, no I/O, no suspension. It limits everything `start` does, the handlers it is handed included. An allocator is an ordinary handler: `FixedBuffer` bumps through the bytes of `scratch`, and when they run out it stops the process, which is why `Process` is in the row. Ask for the heap instead and the checker says why not:

[`tests/readme/realtime_heap.weir`](tests/readme/realtime_heap.weir):

```rust tests/readme/realtime_heap.weir
fn start() -> Int within realtime with Alloc {
    let v = new Voice { pitch: 440 };
    v.pitch
}
```

```text
error[R-BoundSupply]: `start` runs within `realtime`, but the `Alloc` capability supplied for
                      `Alloc` has clause row {heap, block, halt}
  --> tests/readme/realtime_heap.weir:12:5
   |
12 |     start()
   |     ^^^^^^^
   = {heap, block} is not within `realtime`
```

Naming `Alloc` is not the problem: the limit judges the handler supplied for it. The root heap's own clauses allocate from the heap and may block, so a call to `malloc` may wait on a lock; `FixedBuffer`'s clauses only halt, which `realtime`'s ground admits.

### Dependencies you can limit

```
package shop
dep geo path ../geometry with { Panic }
dep units git https://example.com/units.git rev 6a07fbe8240ce03451b22f7e70eceb863c6ea7bf with { Panic }
```

A dependency is a directory or one git commit, written in full. There is no registry and there are no version ranges, so nothing moves until you edit the line, and `weir.lock` pins each commit by a hash of its files. `weir fetch` is the only command that touches the network. Nothing a dependency wrote runs while you check or build: no build scripts, no macros. `with { Panic }` is a *ceiling*: the effects that the code the dependency lets you run may name in its rows, its `pub` functions and also a `drop` block, an impl or a handler, checked against the `.iface` the dependency commits. If the next commit makes one of them take `Alloc` or `std::net::Net`, your build stops with an error that names it and the effect, and the diff of its `.iface` is the whole change you are agreeing to. A dependency that permits `unsafe` code has to be accepted with `unsafe` at the end of its `dep` line. Before tagging a release, `weir interface --since <last tag> <entry file>` ends with one line saying whether the change is breaking, additive or internal to callers, and the semantic-versioning bump that means before and after 1.0. Tutorial lesson 18 covers packages.

### A compiler built for feedback loops

Code now gets written by trial and error against a compiler, by people and increasingly by models, and the quality of the compiler's answers bounds the quality of the code. Weir is designed for that loop ([docs/design.md](docs/design.md) §9):

- **Every rejection names its rule** (`R-Edge`, `R-Linear`, `R-Residual`) and the missing fact. Each of the <!-- n:rules -->102<!-- /n --> rules is specified in [docs/core.md](docs/core.md) and backed by accept and reject cases in the corpus; `weir explain R-Edge` prints a rule's statement, then a small program the rule rejects and the diagnostics it gets.
- **Structured output.** `weir check --format json` gives spans, causal chains and fixes. A fix is marked machine-applicable only when it preserves behaviour; anything that chooses a behaviour stays a suggestion.
- **The checker answers questions.** `weir check --explain <line>` prints what it believed at a line. `weir query type|row|residual|callers …` returns one fact. `weir elaborate` prints the explicit core program: which handler each operation binds to, every implicit drop, every abort edge.
- **Modular checking.** A function is checked against its own signature, and callers read only its interface. An edit's consequences stay local, and `weir interface --check` reports when a `pub` interface changes. `weir interface --since main` classes every item of a change by what its callers can observe (widened, narrowed, body-only), so a review opens only the bodies it names, and `--blame parse` names the commit that last let `parse` do more.
- **Few surprises.** No macros, no significant whitespace, one formatter without options, Rust-like syntax where the semantics match, and new words where they don't (`with`, `on_abort`, no `async`).

What a row does and does not promise: it bounds the authority of the function's own code. A handler that a caller installs runs with the caller's authority, a callback is charged to whoever passes it, and an `extern` row is trusted, which makes it `unsafe`. `weir query residual` answers for a whole program under the handlers it installs.

### Tooling

- **Language server.** `weir lsp` speaks LSP over stdio for `.weir` and `.w` files, with diagnostics and their fixes as code actions, hover (a local's type, a function's signature and doc comment, an effect's operations and their kinds), completion, go to definition, references, document highlights, rename across a package's modules, document symbols and formatting. It works with any LSP client. Completion is a first version.
- **Formatter.** `weir fmt` has one canonical layout and no options. `weir fmt --check <dir>` is the CI gate, and `weir fmt --write <dir>` formats a whole tree.
- **Editors.** `editors/nvim/` is a Neovim runtime directory with syntax, filetype detection and an `lsp.lua` that starts `weir lsp`; add it to `runtimepath`. `editors/vscode/` is a VS Code extension folder (a TextMate grammar and a client for `weir lsp`) to package with `vsce` or symlink; it is not on the marketplace. `editors/tree-sitter-weir/` is a tree-sitter grammar for `.weir` files, with highlight, locals, indent and text-object queries (`just tree-sitter` checks it against every program in the repository); `editors/helix/` has the Helix language and grammar entries wired to it.
- **Tests and docs.** `weir test` runs a package's `#[test]` functions, optionally exploring every schedule (`--explore`) or as a native binary (`--native`). `weir doc` generates an API reference from doc comments as Markdown and HTML; the HTML pages search it by name or path, by signature (`Str -> Result`), by effect (`with Alloc`: what may allocate) and by handled effect (`for Alloc`: its handlers).
- **Playground.** The toolchain written in Weir compiles itself to WebAssembly for a browser playground, which opens the tutorial's lessons as editable programs: <https://weir-lang.org/play/>, with std's API reference at <https://weir-lang.org/std/>. `just playground-serve` builds the site locally (it needs node) and serves it on <http://localhost:8000>.

## How it compares

**Rust.** Weir keeps what Rust got right: ownership and borrowing, `Result` and `?`, traits with Rust's coherence rules, no implicit integer promotion. It is shaped to avoid the rough edges that Rust's compatibility promise now keeps in place; [docs/design.md](docs/design.md) §8 maps most of them to the Weir rule that takes on the obligation.

- **Function colour, `Pin`, `Send` on futures.** Suspension is an effect, so one `serve` runs under blocking threads or an event loop, as shown above. A value that must not move is a kind, built and destroyed in place, with no `Pin`. Thread-safety is checked where a task may start on or move to another thread (R-Spawn, R-Migrate), against what it captures and holds there; Rust also asks for `Send` only at the spawn, but as a bound on the whole future type, which is what leaks into every generic signature above it.
- **The allocator API and infallible allocation.** Allocation is the `Alloc` effect. The handler in scope decides where memory comes from and whether a refused request aborts or returns an error, so one `push` serves both cases and no `try_` twin exists.
- **Safe `mem::forget`** ([RFC 1066](https://rust-lang.github.io/rfcs/1066-safe-mem-forget.html)). Only a `: forget` type may be forgotten. A linear value is consumed on every path, and a destructor runs on every path that does not halt the process unless an `Rc` cycle keeps its value alive (see "Linear types").
- **Async drop and cancellation safety.** A destructor may suspend where nothing can cancel it, and a cancelled task's live linear values are checked (see "Linear types").
- **`as` casts.** There is no `as`. `T::from` exists only where every value fits, `try_from` returns an `Option`, and `wrap` or `sat` say when truncation or clamping is what you mean.
- **Overflow that wraps in release builds by default** ([RFC 560](https://rust-lang.github.io/rfcs/0560-integer-overflow.html)). `+` traps in every build profile; `+%`, `+|` and `checked_add` wrap, saturate or return `None`.
- **Lifetimes.** References are second-class by default: they pass down without annotations, and only a stored reference makes its type carry an origin, which is a set of places, not a duration.

**Koka** also types effects in rows and compiles to C, and its `fun`/`ctl`/`final ctl` operations are where compiling an operation by how it uses its continuation comes from. It uses row variables, reference counting and multi-shot resumptions. Weir has no row variables: higher-order code passes capabilities, as Effekt does. It has no garbage collector or implicit reference counting; it has ownership, regions and linear types. Its continuations are one-shot only, which is what lets a suspended computation be a state machine whose frame size is known at compile time.

**Effekt** is where Weir's lexically scoped handlers and second-class capabilities come from. Weir adds ownership, linear types, regions and native compilation by control kind.

**OCaml 5** is where Weir's one-shot continuations come from. OCaml's effects are untyped (an unhandled effect is a run-time error) and run on a garbage-collected runtime with fibers. Weir's are checked before anything runs.

**Zig** passes its allocator, and now its `Io`, by hand as ordinary parameters. In Weir, both are handlers chosen lexically, and the checker knows which code can reach them: `realtime` proves that none of them is the heap.

**Austral and Vale** are where Weir's linear types come from, and Swift is where `discard` comes from. In Weir, linearity is opt-in per type, and the default is a destructor.

**Ante, Hylo and OxCaml** are the nearest contemporaries: Ante pairs effect handlers with ownership, Hylo makes references second-class through mutable value semantics, and OxCaml's `local` mode is where stack-confined values that cannot escape come from. Weir differs in making allocation, suspension and I/O the same mechanism, and in checking linear values against every edge that mechanism creates.

## Questions

**Do handlers cost anything at run time?** The native backend dispatches every capability statically: a function is compiled once for each combination of handlers it is called with, so no handler is looked up at run time. How an operation is lowered depends on its control kind. A `tail` operation is a direct call that LLVM can inline. An aborting one is a flag its callers test on return. A suspending one turns the function into a state machine whose frame nests in its caller's frame at a size fixed before LLVM runs, so a suspension allocates nothing unless recursion makes the number of frames dynamic. A spawned task's frame comes from its executor's table.

The price is in the compilation model: a build is whole-program and from source, with one instance per handler combination, no separate compilation and no stable ABI. In `bench/iter`, a pipeline pushed through a generator effect whose `yield` is a `tail` operation takes the same number of cycles as Rust's iterator chain, and so does one whose `yield` is declared suspending while its handlers only resume at their end, which the compiler runs as calls; one whose consumer holds the producer, so that each element reaching it suspends the producer, takes about 2.6 times as many.

**Why no multi-shot continuations?** A continuation's frames hold borrows and linear values, and resuming it twice would duplicate them. So a continuation is linear: it is resumed or cancelled exactly once, by its owner ([docs/design.md](docs/design.md) §13, item 69). Generators, async I/O, schedulers and the simulator's worlds are built on that. The explorer does not need multi-shot continuations either: it re-runs the program from `main` for each path.

**Is there a garbage collector?** No. Memory is managed by ownership and borrowing, as in Rust. Arenas and pools are regions, each one a handler for `Alloc` and named in types (`Box<T> in r`). `Rc` and `Arc` are opt-in. A cycle of them can leak memory and skip the destructors of what it holds, as in Rust, but it can never hold a linear value, a borrow or a region.

**How do you know the checker is sound?** Part of it is proved and the rest is tested; "Status" below states exactly which is which. What each guarantee rests on (a Lean proof, the model differential, the run-time monitors, or the checker's rules alone) is in [docs/guarantees.md](docs/guarantees.md). A monitor firing on a program the checker accepted is a soundness bug, and [CONTRIBUTING.md](CONTRIBUTING.md) explains how to hunt for one.

**What doesn't work yet?** [docs/roadmap.md](docs/roadmap.md) "Known issues" is the full list. The ones you will meet first:

- Native binaries need LLVM clang 23.1 or newer on Linux or, experimentally, macOS 13+ (Intel or Apple Silicon).
- Calling C covers C functions linked by name (`extern "C" fn … link "sym" { model }`, whose Weir model runs under `weir run`) and C libraries with authority as foreign effects (tutorial lesson 19), but no C structs, callbacks or record and replay of a foreign effect yet.
- `std::net` is IPv4 TCP: no IPv6, UDP, name resolution or TLS.
- A closure passed to an iterator adapter performs its effects in the row of the code that pulls it: `map(|x| x + 1)` needs `Panic` there, because `+` may trap, and `map(|x| x +% 1)` is what you write without it. A spawned task's value comes back through a `std::task::Join` declared before the executor's `with`, a channel or an atomic.
- Index facts relate two variables (`x - y <= c`). Proving `xs[lo + w]` in bounds over three variables takes a `let` per step or a guard. A count that `recv` returns carries the bound its function declares (`Ok(k) => k <= b.len`, for the view it was handed), but `got + k <= b.len()` over a view `&mut b[got..]` relates three values, so slicing there still needs `if k <= b.len() - got`.
- The simulator interleaves tasks at waits, I/O, spawns, and after each atomic operation and critical section, but never inside a critical section. A history that pauses a task between two atomics replays in the interpreter only. A network cut heals by resetting what it stalled, never by delivering it.
- Divergence and stack depth are not in a row: an empty-row function may loop forever, and one that recurses too deep halts the process with `stack overflow`.

**Was this written by AI?** Mostly, under one person's direction; "Status" says how, and what checks the result.

**Is it like Rust with effects bolted on?** If you know Rust, [docs/coming-from-rust.md](docs/coming-from-rust.md) lists what differs, one short program per point.

**Why "Weir"?** A weir is a low dam that controls how a river flows. Handlers do the same for effects.

## Numbers

Measured on one host (AMD Ryzen 9 5950X, 16 cores, Linux 7.3.6, clang 23.1.5) at a load average below 4, on master a348fd881, 2026-11-28, each bench run twice. The method, every column, the load and the spreads are in the source files. Read them as "in the same range as", not as a ranking: the comparators are small hand-written programs doing the same work, the margins are within what the same binary moves between runs, and nobody else has reproduced them yet.

- **HTTP** ([bench/http/results.md](bench/http/results.md), the first table, 2026-11-28; `oha` over loopback, a 12-byte body, median of three 10 s runs). The servers are Weir's `examples/http` on io_uring, a hand-written responder on tokio (epoll) and one in C on liburing.

  | eight cores | req/s, 64 conns | req/s, 255 conns | req/s, no keep-alive | p99 µs, 64 conns |
  |---|---:|---:|---:|---:|
  | Weir, io_uring | 1,336,984 | 1,484,263 | 264,066 | 77 |
  | tokio | 1,158,683 | 1,465,197 | 204,562 | 232 |
  | C, liburing | 1,328,990 | 1,442,898 | 259,459 | 76 |

  So: level with C on the same kernel interface (1.01× to 1.03×), and 1.01× to 1.29× tokio; the second pass agrees within 1% on every throughput cell. Pinned to two CPUs, Weir on io_uring is 1.13× tokio and Weir on epoll, tokio's interface, is 0.99× to 1.01×; there, without keep-alive, Weir's p99 is 3.5 to 4.5 ms to tokio's 2.5. At saturation on two CPUs Weir and tokio spend the same instructions and cycles per request; below saturation Weir spent more CPU per request than tokio when last measured (2026-11-08).
- **Kernels against hand-written Rust** ([bench/kernels/results.md](bench/kernels/results.md); each Weir program has a Rust twin with the same algorithm and data layout, both at `-O2` without LTO; hyperfine medians of 15 runs). Wall time, Weir over Rust, on 2026-11-28 at load 1 to 3, over three passes: arena parsing 0.80 to 0.81, a real-time audio ring 0.91 to 0.98, an open-addressing set 0.95 to 0.97, std's `HashMap` against Rust's 0.75, `String` formatting against `write!` 0.66 to 0.68, a byte histogram whose checks the compiler proves away 1.00. `weir build -O` aligns loops to 64 bytes (`-falign-loops=64`); the Rust twins use rustc's default.
- **Iterators** ([bench/iter/results.md](bench/iter/results.md), 2026-11-30, load 1). A `map`/`filter`/`sum` chain over closures, pinned to one quiet core: 560 to 570 M cycles against 634 to 641 M for Rust's iterator chain (0.88× to 0.90×); unpinned, 560 to 564 M against 634 M (0.88× to 0.89×). Every adapter and closure is inlined, with no indirect call and no allocation. The same pipeline pushed through a generator effect takes 634 to 640 M, whether its `yield` is a `tail` operation or a suspending one whose handlers resume at their end: the compiler runs those in place, as calls (8,511 to 8,547 M on 2026-11-29, when each was a suspension). Where the sink holds the producer's continuation, so that each element reaching it suspends the producer, 1,606 to 1,683 M (2.5× to 2.7× the chain).
- **Building** (this host, 2026-12-08, `weir` pinned to four whole cores beside a host load of 33, clang 23, the runtime's objects cached, `weir` built with `cargo build --release`, means of 30 and 10 runs): `weir check` of the HTTP server (`examples/http/evented.weir`) takes 0.13 s and `weir build -O` 0.60 s, for a 204 KB dynamically linked binary; `weir check` of a hello-world takes 8 ms.

## Status

Weir is a research language at its first public release, 0.1.0. What holds today:

<<<<<<< HEAD
- **Proved in Lean 4** (`model/`, no `sorry`, Lean's three axioms only), about *Kernel W*, a fragment of the core language: handlers, aborts and cleanup; one-shot continuations; borrows, assignment and handler state. Two things are proved. First, a checker written in the model is sound on all three: no reachable state of a program it accepts gets stuck on a monitor (`w4_sound`, `wf_step_loan`). The statement is about monitors only: the model's machine can also end ill-formed (a store lookup that finds nothing, an operand of the wrong shape) or inconclusive, neither counts as stuck, and no theorem excludes them. Second, on the first two, the model's transcription of `weir check` accepts only what that checker accepts (`kw_check_sound_W3`), under side conditions of which three exclude programs `weir check` accepts and the others are bounds of the model's total functions and facts the parser establishes; for borrows and handler state that step is in progress. Regions, pools and allocators are modelled, and their soundness is stated but not proved. What ties the transcription to the Rust checker is a differential test, not a proof: `just model-diff` holds the two to the same verdict on the corpus cases inside the fragment, <!-- n:model-diff-cases -->1,679<!-- /n --> of them. Of the repository's real programs, 54 of their 2,924 functions lay inside Kernel W when measured on 2026-11-28 (`python3 scripts/metrics.py --kernel-reach`); that counts what the model can state, its unproved parts included, not what is proved: by the proved checker alone, `just certify` certified 146 of the 3,535 programs `weir check` accepted in the repository's tests and examples (2026-11-22). [model/README.md](model/README.md) states each theorem and its hypotheses.
- **Tested, not proved**: everything else, which is most of the language: regions, concurrency, the surface language's elaboration and the native compiler. The oracle is the corpus: <!-- n:accept -->2,869<!-- /n --> programs that must be accepted, each explored under the interpreter's monitors, and <!-- n:reject -->4,993<!-- /n --> that must be rejected, each naming the rules and lines it trips ([docs/corpus.md](docs/corpus.md)). A random program generator, a program-mutation fuzzer and AFL targets work beside it, and the maintainer mutation-tests every merge.
||||||| c76c1b424e
- **Proved in Lean 4** (`model/`, no `sorry`, Lean's three axioms only), about *Kernel W*, a fragment of the core language: handlers, aborts and cleanup; one-shot continuations; borrows, assignment and handler state. Two things are proved. First, a checker written in the model is sound on all three: no reachable state of a program it accepts gets stuck on a monitor (`w4_sound`, `wf_step_loan`). The statement is about monitors only: the model's machine can also end ill-formed (a store lookup that finds nothing, an operand of the wrong shape) or inconclusive, neither counts as stuck, and no theorem excludes them. Second, on the first two, the model's transcription of `weir check` accepts only what that checker accepts (`kw_check_sound_W3`), under side conditions of which three exclude programs `weir check` accepts and the others are bounds of the model's total functions and facts the parser establishes; for borrows and handler state that step is in progress. Regions, pools and allocators are modelled, and their soundness is stated but not proved. What ties the transcription to the Rust checker is a differential test, not a proof: `just model-diff` holds the two to the same verdict on the corpus cases inside the fragment, <!-- n:model-diff-cases -->1,679<!-- /n --> of them. Of the repository's real programs, 54 of their 2,924 functions lay inside Kernel W when measured on 2026-11-28 (`python3 scripts/metrics.py --kernel-reach`); that counts what the model can state, its unproved parts included, not what is proved: by the proved checker alone, `just certify` certified 146 of the 3,535 programs `weir check` accepted in the repository's tests and examples (2026-11-22). [model/README.md](model/README.md) states each theorem and its hypotheses.
- **Tested, not proved**: everything else, which is most of the language: regions, concurrency, the surface language's elaboration and the native compiler. The oracle is the corpus: <!-- n:accept -->2,869<!-- /n --> programs that must be accepted, each explored under the interpreter's monitors, and <!-- n:reject -->4,993<!-- /n --> that must be rejected, each naming the rules and lines it trips ([docs/corpus.md](docs/corpus.md)). A random program generator, a program-mutation fuzzer and AFL targets work beside it, and the maintainer mutation-tests every merge.
=======
- **Proved in Lean 4** (`model/`, no `sorry`, Lean's three axioms only), about *Kernel W*, a fragment of the core language: handlers, aborts and cleanup; one-shot continuations; borrows, assignment and handler state. Two things are proved. First, a checker written in the model is sound on all three: no reachable state of a program it accepts gets stuck on a monitor (`w4_sound`, `wf_step_loan`). The statement is about monitors only: the model's machine can also end ill-formed (a store lookup that finds nothing, an operand of the wrong shape) or inconclusive, neither counts as stuck, and no theorem excludes them. Second, on the first two, the model's transcription of `weir check` accepts only what that checker accepts (`kw_check_sound_W3`), under side conditions of which three exclude programs `weir check` accepts and the others are bounds of the model's total functions and facts the parser establishes; for borrows and handler state that step is in progress. Regions, pools and allocators are modelled, and their soundness is stated but not proved. What ties the transcription to the Rust checker is a differential test, not a proof: `just model-diff` holds the two to the same verdict on the corpus cases inside the fragment, <!-- n:model-diff-cases -->1,679<!-- /n --> of them. Of the repository's real programs, 54 of their 2,924 functions lay inside Kernel W when measured on 2026-11-28 (`python3 scripts/metrics.py --kernel-reach`); that counts what the model can state, its unproved parts included, not what is proved: by the proved checker alone, `just certify` certified 146 of the 3,535 programs `weir check` accepted in the repository's tests and examples (2026-11-22). [model/README.md](model/README.md) states each theorem and its hypotheses.
- **Tested, not proved**: everything else, which is most of the language: regions, concurrency, the surface language's elaboration and the native compiler. The oracle is the corpus: <!-- n:accept -->2,869<!-- /n --> programs that must be accepted, each explored under the interpreter's monitors, and <!-- n:reject -->4,993<!-- /n --> that must be rejected, each naming the rules and lines it trips ([docs/corpus.md](docs/corpus.md)). A random program generator, a program-mutation fuzzer and AFL targets work beside it, and the maintainer mutation-tests every merge.
>>>>>>> r16610-rulings
- **Holes have been found, and more will be.** The maintainers' decision log records hundreds of fixes of a program the checker accepted and a monitor caught, found by the generators, the fuzzers, the proofs, review, scripted searches, outside test suites and outside authors. Six found in November 2026: by a scripted search that hands one handler to two capabilities, a struct's destructor that re-entered a handler's clause while it was busy; by an agent writing a program to a specification, a function returning a slice of its own local array; two found by a scripted hunt before release and closed in it, a limited function handed a capability by a caller that was itself limited, so the heap's allocator ran inside code whose limit excludes it, and a handler whose state reached an arena below two borrows, releasing it inside a limited block where its allocator ran; and two found in the last pass before the tag: by an outside review, `String` methods that left a string's bytes not UTF-8 when the caller's closure or an allocation aborted part-way, which safe code could then read as a character; and by the mutation fuzzer, a variant view (`match &e { [v](p) => … }`) that took no loan on what it borrowed, so a write could change the value under the view. Five more were found by review of the last round's branches at the release candidate `0604ababd` and closed before any tag: four where a limited function ran an allocator its limit excludes, or a value read out of a pool outlived the local it borrowed (decisions 11383, 11384, 11386, 11387), and a fact about a returned struct literal judged on a value a later field had overwritten (decision 11585). Since 2026-12-06 about a hundred more were closed, most of them ways to keep a borrow past what it borrows: through a mutex, a handler's state, a callee's store, or an `&mut` pointed somewhere else. About three in four were found by reviews told to break a change, the rest by scripted hunts, the program generator and, this month, a second checker written in Weir. None is known open as of 2026-12-24; one that is found is listed in [docs/roadmap.md](docs/roadmap.md#known-issues) "Soundness" with what a program must write to meet it. [docs/roadmap.md](docs/roadmap.md#soundness-holes-found-and-closed-before-01) lists the holes closed before 0.1 by what found each, a place to start looking for the next. If you find one, that is the most useful report there is ([CONTRIBUTING.md](CONTRIBUTING.md), "The soundness challenge").
- **0.x churn.** Every 0.x release may change syntax, rules and the standard library without a deprecation period. Each release migrates every program in this repository (examples, tutorial, corpus) and says what changed in [CHANGELOG.md](CHANGELOG.md). Pin a version if you build on it. This is deliberate: Rust's editions must keep crates of every edition interoperating ([the edition guide](https://doc.rust-lang.org/edition-guide/editions/index.html)), so a regret that crosses crate boundaries, such as safe `mem::forget`, stays for good. 0.x is when Weir fixes its own regrets, before a 1.0 locks them in. [docs/roadmap.md](docs/roadmap.md) says what 1.0 waits for.

### Weir in Weir

`selfhost/` is a second `weir`, written in Weir: checker, interpreter, assembler, linker and runtime, in one file for Linux on x86-64 or aarch64 that needs no clang, no C library and no Rust. `just bootstrap` has it compile itself until the result is the same file twice, and fails when it is not, or when it refuses its own source. The Rust `weir` is still the one to install, and only it decides that a program is accepted. [docs/selfhosting.md](docs/selfhosting.md) has the map, how a tree without Rust begins, and what this one cannot do yet.

### How this was built

Weir was written in seven weeks by one person directing coding agents, which wrote most of the code, the proofs and these documents. That is why the project leans so hard on mechanical evidence: a corpus whose reject cases name the exact rule and line, run-time monitors that check the checker, generators and fuzzers, mutation testing of every merge, and a Lean model. Nothing here asks you to trust that someone read every line. It asks you to run the checks, and to try to break them. The agents' working records, among them the maintainers' decision log, are kept outside this repository; the code and docs cite its entries by number ("decision 4571") as provenance ([CONTRIBUTING.md](CONTRIBUTING.md) invariant 3).

## Documentation

1. [docs/tutorial.md](docs/tutorial.md): learn Weir by running programs; it opens with a fifteen-minute path. [docs/coming-from-rust.md](docs/coming-from-rust.md) is the short version for Rust programmers, and [examples/README.md](examples/README.md) indexes the examples.
2. [docs/reference.md](docs/reference.md): the language construct by construct, each with its grammar and a program that was run. The standard library's API reference is generated from its doc comments: `weir doc --std --out <dir>` writes it as Markdown and HTML, and `weir doc` does the same for your own package.
3. [docs/concepts.md](docs/concepts.md): the model on one screen: effects, control kinds, regions, run results. For a coding agent, [skills/weir/SKILL.md](skills/weir/SKILL.md) is an [Agent Skill](https://agentskills.io) that teaches it to write Weir: `npx skills add weir-lang/weir`, or copy `skills/weir` into the directory your agent reads skills from.
4. [docs/design.md](docs/design.md): why the language is shaped this way, what is built and what is only designed, with prior art.
5. [docs/roadmap.md](docs/roadmap.md): what works, known issues, what is next, what 1.0 waits for. [CHANGELOG.md](CHANGELOG.md) says what each release changed.
6. For contributors: [CONTRIBUTING.md](CONTRIBUTING.md), [docs/architecture.md](docs/architecture.md), [docs/commands.md](docs/commands.md); [docs/core.md](docs/core.md) has the rules of Core W, the explicit core language every program elaborates to, with [docs/surface.md](docs/surface.md) (the elaboration), [docs/syntax.md](docs/syntax.md) and [docs/core-examples.md](docs/core-examples.md) for writing it; [model/README.md](model/README.md) states the Lean theorems. Security reports: [SECURITY.md](SECURITY.md).

## Licence

Dual-licensed under [MIT](LICENSE-MIT) or [Apache 2.0](LICENSE-APACHE), at your option. Unless you state otherwise, any contribution you submit for inclusion is licensed the same way, without additional terms.
