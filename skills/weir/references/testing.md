# Testing

Six steps, from a function to a program that crashes. Take each only when the one before it is not enough.

## 1. A test

`#[test] fn name() with Alloc, Panic { … }` beside the code, run by `weir test main.weir`, one by `--filter name`. It fails when it panics.

- `assert_eq(got, want)` shows both. A type of your own needs `Debug` and `Eq` for it; `assert(x is Err(NotNumber(2)), "…")` needs neither. A `Buf<u8>` is compared as `assert_eq(&out[..], b"…")`.
- `assert_ok(r)` answers the value of an `Ok`; it takes an error that owns memory, which `expect` does not.
- A table is `each_row(&[("1", 1), ("x", 0)], |&(text, want)| assert_eq(f(text), want))`: all its rows are checked and those that fail are named. Files are made before it, under `with MemFs(slots());`, for all rows; a row may run a whole program by `ran`. A loop over sizes compares the size too: `assert_eq((n, f(n)), (n, 0))`.
- Text is compared by `assert_text(&x, "…")`, which takes any `Display`, a `Buf<u8>` too, byte for byte. A long one is `assert_lines(&x, "…")`, written as it looks, from the line after the opening quote to a closing quote on its own line; the margin is not of it.
- Code that must panic: `expect_panic(|| f(0))` answers the message.
- Imports that only tests use stand with the others; there is no separate test module.
- A test that ends `inconclusive` ran out of its million steps, and one that passes does not say how near it came: `weir test --native main.weir` has no limit, `--max-fuel 100000000` a higher one. Make the size of a buffer or a table a parameter, so that a test takes a small one.

## 2. Code that reads, writes, waits or connects

The code names the effect; the test installs a handler that answers from memory. So keep the root's effects out of the code to test: `main` alone names `Sys` or `Stdout`, and hands on a `Dir`, or installs `StdoutWrite` around code whose row says `Write`.

| The code's row | In a test |
|---|---|
| `Stdin`, `Stdout`, `Stderr`, `Env`, `Exit`: a whole program | `ran(&[b"-n", b"2"], b"its input", \|\| run())` of `std::program` answers `out`, `err` and `code`; `run` is all that `main` does; where it has `Sys`, so has the test |
| `Stdin` alone; `Env` alone | `SimStdin(b"one\ntwo\n", atomic(0))` of `std::program`; `GivenEnv(b"", &[b"-n"], &[b"HOME=/h"])` of `std::env` |
| `Write` | `BufWrite(&mut out)`, beside files only where the code's row says `Fs local`; `FailingWrite(BrokenPipe)` for an output that breaks |
| `Fs` | `MemFs(slots())` of `std::memfs`, its directory `root()`; the test's row has `Loopback` |
| `Fs`, what fails or is to outlive a power cut | `each_fault`, `every_cut` and `disk_world` of `std::sim`: steps 3 and 4 |
| `Clock` | `SimClock(0)`: `sleep` moves it at once |
| `Log` | `Capture(&mut out, Info)`, or `Discard` |
| `Random` | `XoshiroRandom(Xoshiro::seed(1))` |
| `Net`, `Tasks` | `net_world(…)` and `world(…)` of `std::sim`: [tasks-and-network.md](tasks-and-network.md) |
| `Alloc` | a handler that counts or refuses: [memory.md](memory.md) |
| an effect of your own | a handler that plays a script |

- `main` installs handlers and calls one function, `run(…) -> ExitCode`, which does the rest. The tests call `run` as well: a loop or a wiring written again in a test proves only the copy. `run(…).code` is the exit status.
- A test's row lists what the test itself needs.
- `with MemFs(slots());` as a statement holds to the end of the test. The value the block ends in is its answer, which takes `Panic`.
- A file's `modified` is the device's time, under `MemFs` and `net_world` too: `SimClock` does not move it. Between two writes that are to differ, `{ with BlockingClock; sleep(Duration::MILLISECOND) }` of `std::time`, with `Sys` in the test's row.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Dir, Fs};
use std::io::{BufWrite, FailingWrite, Write, read_line, write_fmt};
use std::log::{Capture, Log, Warn, warn};
use std::memfs::{MemFs, root};
use std::program::{SimStdin};
use std::sim::{SimClock};
use std::test::{assert, assert_eq, assert_ok};
use std::time::{Clock, Duration, sleep};

// Reads through `Stdin` and writes through `Write`, so that a test supplies both. `main` runs it
// under `with StdoutWrite`.
fn double() -> Result<Unit, ErrorKind> with Alloc, Stdin, Write {
    let line: Buf<u8> = Buf::new();
    while read_line(&mut line)? {
        match line.as_slice().trim().parse_int() {
            Ok(n) => write_fmt(f"{n *| 2}\n")?,
            Err(_) => write_fmt("?\n")?,
        };
        line.clear()
    }
    Ok(())
}

fn doubled(input: &[u8]) -> Buf<u8> with Alloc, Panic {
    let out: Buf<u8> = Buf::new();
    with SimStdin(input, atomic(0)) { with BufWrite(&mut out) { assert_ok(double()) } };
    out
}

#[test]
fn doubles_each_line() with Alloc, Panic {
    assert_eq(&doubled(b"1\n-20\nx\n3")[..], b"2\n-40\n?\n6\n");
    assert(doubled(b"").is_empty(), "nothing in, nothing out")
}

#[test]
fn a_closed_output_ends_it() with Alloc, Panic {
    with SimStdin(b"1\n2\n", atomic(0));
    with FailingWrite(BrokenPipe);
    assert_eq(double(), Err(BrokenPipe))
}

fn longest(dir: &Dir) -> Result<Buf<u8>, ErrorKind> with Alloc, Fs {
    let best: Buf<u8> = Buf::new();
    for entry in &dir.read_dir()? {
        let text = dir.read_all(entry.file_name())?;
        if best.len() < text.len() { best = text }
    }
    Ok(best)
}

#[test]
fn finds_the_longest_file() with Alloc, Loopback, Panic {
    with MemFs(slots());
    let dir = root().expect("a root");
    dir.write_all(b"a", b"one").expect("a written");
    dir.write_all(b"b", b"three").expect("b written");
    assert_eq(&assert_ok(longest(&dir))[..], b"three")
}

// What no std module simulates is an effect of the program's own; its handler here is a script.
effect Remote {
    fn ask(n: u32) -> Result<u32, ErrorKind>;
}

handler Silent(mut times: u32) for Remote {
    fn ask(n) {
        let times = self.times;
        if times == 0 { return Ok(n) };
        self.times = times - 1;
        Err(TimedOut)
    }
}

fn patient(n: u32) -> Result<u32, ErrorKind> with Clock local, Log, Remote {
    for wait in [100, 200] {
        match ask(n) {
            Err(TimedOut) => warn(f"no answer to {n}"),
            answer => return answer,
        };
        sleep(Duration::from_millis(wait))
    }
    ask(n)
}

#[test]
fn asks_again_after_each_wait() with Alloc, Panic {
    let logged: Buf<u8> = Buf::new();
    with Capture(&mut logged, Warn) {
        with SimClock(0);
        with Silent(2);
        assert_eq(patient(7), Ok(7));
        assert_eq(now(), 300_000_000)
    };
    assert_eq(&logged[..], b"WARN no answer to 7\nWARN no answer to 7\n")
}
```

## 3. Each failure in turn

`each_fault(|fault| …)` of `std::sim` runs its closure with the first operation that may fail failing, then with the second alone, and so on. The closure is the whole test: it makes the files, runs the code by `disk_faults(Disk { fail: 1, full: 1, names: 1 }, || save(&dir))`, and says what holds after. `fault.struck()` tells whether something failed: for code that answers every failure, `assert_eq(saved.is_err(), fault.struck())` finds one that is hidden, and one that has no cause; code that tries again says what holds instead. Each time the tree is empty. For another effect, a handler that asks `fault(10)` of `Draw` and hands on what does not fail. The program of step 6 begins with one.

## 4. What a power cut leaves

A write is on the disk once `sync` of its file has answered, or `close`, which syncs; a new name, or a `rename`, once `sync` of its directory has. `every_cut(make, run, check)` runs `run` once for each of its file operations, cuts the power there, and calls `check` once for each state the disk may then be in: every unsynced name and write lost, kept or torn. Nothing is drawn, so what passes is proved for that run. What `run` was told is durable goes in an `Atomic` outside the disk.

`disk_world` adds operations that fail, drawn from a seed, and starts the program again after each crash. It finds what `every_cut` cannot: a sync that failed, a program that starts again, reads the bytes, which are still readable, and builds on them. Without the call of `settle` below seed 43 loses a number that was acknowledged; without `dir.sync()` in `append`, or without the check of `sum`, the first test fails.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Dir, Fs};
use std::hash::{crc32};
use std::memfs::{MemFs, root};
use std::sim::{Disk, Draws, disk_world, every_cut};
use std::test::{assert};
use std::wire::{Cursor, put_u32_le};

// A log of numbers: four bytes each, then their CRC-32, so that a half-written one shows.
fn read(dir: &Dir) -> Result<Buf<u32>, ErrorKind> with Alloc, Fs local {
    let all: Buf<u32> = Buf::new();
    let text = match dir.read_all(b"log") {
        Err(NotFound) => return Ok(all),
        r => r?,
    };
    let c = Cursor::new(&text);
    while let (Some(n), Some(sum)) = (c.get_u32_le(), c.get_u32_le()) {
        if sum != check(n) { break };
        all.push(n)
    };
    Ok(all)
}

fn check(n: u32) -> u32 {
    crc32(0, &n.to_le_bytes())
}

// Writes `n` as record `at`, over what a power cut left there. `Ok` once it is on the disk.
fn append(dir: &Dir, at: usize, n: u32) -> Result<Unit, ErrorKind> with Alloc, Fs local, Panic {
    let record: Buf<u8> = Buf::new();
    put_u32_le(&mut record, n);
    put_u32_le(&mut record, check(n));
    let log = dir.open_or_create(b"log")?;
    log.write_all_at(&record, at * 8)?;
    // The bytes, then the name of a new file.
    log.close()?;
    dir.sync()
}

const NUMBERS: [u32; 3] = [7, 8, 9];

#[test]
fn what_was_acknowledged_is_there_after_any_power_cut() with Alloc portable, Loopback, Panic {
    with MemFs(slots());
    let told = atomic(0usize);
    every_cut(
        // Before each run: the disk as it is to be found. Everything here is durable.
        |_dir| told.store(0, SeqCst),
        // The run that is cut: it notes what it was told, outside the disk.
        |dir| {
            for &n in &NUMBERS, at in 0.. {
                if append(dir, at, n).is_err() { return };
                told.store(at + 1, SeqCst)
            }
        },
        // The next start: what must hold of what is left.
        |dir, _done| {
            let all = read(dir).expect("the log opens");
            assert(told.load(SeqCst) <= all.len(), "a number was acknowledged and is lost");
            assert(NUMBERS.starts_with(&all), "the log holds something else")
        },
    )
}

// Puts a new log of `all` in the place of the old.
fn settle(dir: &Dir, all: &[u32]) -> Result<Unit, ErrorKind> with Alloc, Fs local {
    let text: Buf<u8> = Buf::new();
    for &n in all {
        put_u32_le(&mut text, n);
        put_u32_le(&mut text, check(n))
    };
    dir.write_all(b"log.new", &text)?;
    dir.rename(b"log.new", b"log")?;
    dir.sync()
}

// One start of the program: checks what is there, then goes on from it.
fn start(dir: &Dir, told: &Atomic<usize>) -> Result<Unit, ErrorKind> with
    Alloc portable,
    Fs local,
    Panic,
{
    let all = read(dir)?;
    assert(told.load(SeqCst) <= all.len(), "a number was acknowledged and is lost");
    // A failed sync leaves bytes that can be read and are on no disk: what this start builds on is
    // written anew.
    settle(dir, &all)?;
    for &n in &NUMBERS, at in 0.. {
        if at < all.len() { continue };
        append(dir, at, n)?;
        told.store(at + 1, SeqCst)
    };
    Ok(())
}

// Of a hundred operations ten fail, and after ten the machine goes down and starts again. A program
// that ends in an error is started again, on the same disk.
#[test]
fn it_goes_on_after_a_failed_operation() with Alloc, Loopback, Panic {
    for seed in 41..46 {
        let told = atomic(0usize);
        let disk = Disk { fail: 10, crash: 10 };
        disk_world(Draws::Seed(seed), disk, || {
            let dir = root().expect("a root");
            for _ in 0..20 { if start(&dir, &told).is_ok() { break } }
        })
    }
}
```

Keep `run` short, two or three operations of the store: the outcomes multiply with each file left unsynced. Run many seeds by `weir test --native`.

## 5. Any input

`std::prop::check` runs a closure on 140 cases, the simplest first, and shows the simplest that fails with a line, `kept("1.0.2", || …)`, that keeps it as a test. Prefer it where a rule holds of every input: what is written reads back, a container answers as a plain list does, the order of the work does not matter.

- `any()` is a value of any type (`impl Arbitrary for T = DeriveArbitrary;` for yours, which needs `Debug`), `any_in(1..=12)` one of a range, `any_of(&xs)` one of a slice, `while more() { … }` goes round any number of times. Draw where you need the value, between two calls of the code too.
- `more()` is an operation of the case, not an import. A function that draws has `Case` in its row, `use std::prop::{Case};`, and `Alloc` where it calls `any`. A type whose fields must agree takes `impl Arbitrary for Span { fn arbitrary() -> Span with Case { let lo = any_in(0..100); Span { lo, hi: any_in(lo..=100) } } }`.
- A closure that returns early passes: where most cases may, count the others in a local outside and assert on it after.
- A test that runs out of steps takes fewer cases, `check_n(40, || …)`. Compiled, by `weir test --native`, it may take a hundred thousand.
- A `check` that passes has seen 140 cases, mostly of a few small values, and no list of bytes past 63. Draw on purpose what the code treats apart: a size, `any_in(250..260)`; a constant, `any_of(&[3599, 3600, 3601])`; for a parser, a valid text with some bytes changed.

```weir
use std::buf::{Buf};
use std::debug::{Debug, DeriveDebug};
use std::prop::{Arbitrary, DeriveArbitrary, any, any_in, check};
use std::test::{assert_eq};

// The last `room` numbers pushed.
struct Recent {
    room: usize,
    held: Buf<u8>,
    next: usize,
}

impl Recent {
    fn push(&mut self, x: u8) with Alloc, Panic {
        if self.held.len() < self.room { self.held.push(x) } else { self.held[self.next] = x };
        self.next = (self.next + 1) % self.room
    }
    fn oldest(&self) -> Option<u8> with Panic {
        if self.held.len() == 0 { return None };
        Some(if self.held.len() < self.room { self.held[0] } else { self.held[self.next] })
    }
}

enum Op: copy {
    Oldest,
    Push(u8),
}

impl Debug for Op = DeriveDebug;

impl Arbitrary for Op = DeriveArbitrary;

#[test]
fn keeps_the_last_ones() with Alloc, Panic {
    check(|| {
        let room = any_in(1..=4);
        let recent = Recent { room, held: Buf::new(), next: 0 };
        let all: Buf<u8> = Buf::new();
        while more() {
            match any() {
                Push(x) => {
                    recent.push(x);
                    all.push(x)
                },
                Oldest => {
                    let last = &all[all.len() -| room..];
                    assert_eq(recent.oldest(), last.get(0).copied())
                },
            }
        }
    })
}
```

## 6. Any input, with failures, crashes and tasks

In a `check` what may go wrong is an input like the others: the case that fails has the fewest faults, the soonest crash and the least reordering that do it.

- A handler asks `fault(30)`, with `Draw` in its row, whether this request fails; `disk_faults(Disk { fail: 10, names: 10 }, || …)` asks it for each file operation.
- `power_cut(cut, how, || …)` cuts the power at operation `cut`, and `how` says what is lost of the unsynced: draw both.
- `drawn_world(0, || …)` and `drawn_net_world` run tasks in an order the case draws ([tasks-and-network.md](tasks-and-network.md) has `world`, the same from a seed).
- Assert anywhere, the body of a drawn world included. In a task and in the scope of a `MemFs`, which no panic may leave, the assertion stands in `in_case(|| …)`. The code that the power is cut under is a function without `Panic` in its row.
- The files of a `MemFs` outlast it, and only `each_fault` removes them: begin a case by removing them.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Dir, Fs};
use std::memfs::{MemFs, MemTree, root};
use std::prop::{Case, any, any_in, check_n, in_case};
use std::sim::{Disk, disk_faults, each_fault, power_cut};
use std::test::{assert, assert_eq};

// Notes of a byte each, in one file. One that `add` answered `Ok` for is there for good.
fn notes(dir: &Dir) -> Result<Buf<u8>, ErrorKind> with Alloc, Fs {
    match dir.read_all(b"notes") {
        Err(NotFound) => Ok(Buf::new()),
        read => read,
    }
}

fn add(dir: &Dir, note: u8) -> Result<Unit, ErrorKind> with Alloc, Fs {
    let all = notes(dir)?;
    all.push(note);
    dir.write_atomic(b"notes", &all)
}

// Each operation fails once: the caller is told, and the file is the old one or the new one.
#[test]
fn a_failure_is_told() with Alloc, Loopback, Panic {
    let n = each_fault(|fault| {
        with MemFs(slots());
        let dir = root().expect("a root");
        let added = disk_faults(Disk { fail: 1, full: 1, names: 1 }, || add(&dir, 7));
        assert_eq(added.is_err(), fault.struck());
        let kept = notes(&dir).expect("read");
        assert(&kept[..] == b"" || &kept[..] == b"\x07", "half a file")
    });
    assert(n > 0, "there were operations to fail")
}

fn add_each(dir: &Dir, todo: &Buf<u8>, told: &Atomic<usize>) with Alloc, Fs {
    for &x in todo {
        if add(dir, x).is_ok() {
            let _ = told.fetch_add(1, SeqCst);
        }
    }
}

// The disk of a `MemFs` outlasts it, so a case begins with a clean one.
fn clean() -> Dir with MemTree local, Panic {
    let dir = root().expect("a root");
    let _ = dir.remove(b"notes");
    dir.sync().expect("synced");
    dir
}

// Any notes, the power cut at any operation, and any part lost of what was not synced.
fn after_a_crash() with Alloc, Case, Loopback {
    let todo: Buf<u8> = any();
    let (cut, how) = (any_in(0..40), any_in(0..9));
    with MemFs(slots());
    in_case(|| {
        let dir = clean();
        let told = atomic(0usize);
        let _ = power_cut(cut, how, || add_each(&dir, &todo, &told));
        let kept = notes(&dir).expect("read");
        assert(kept.len() >= told.load(SeqCst), "one that was told is gone");
        assert(todo.starts_with(&kept), "others than were added")
    })
}

// Forty cases, since a disk takes steps.
#[test]
fn a_crash_loses_nothing_told() with Alloc, Loopback, Panic {
    check_n(40, || after_a_crash())
}
```
