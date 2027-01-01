# Testing code that reads, writes, waits or connects

The code names the effect; the test installs a handler that answers from memory. So keep the root's effects out of the code to test: `main` alone names `Sys` or `Stdout`, and hands on a `Dir`, or installs `StdoutWrite` around code whose row says `Write`.

| The code's row | In a test |
|---|---|
| `Stdin` | `SimStdin(b"one\ntwo\n", 0)` of `std::sim` |
| `Write` | `BufWrite(&mut out)`, beside files only where the code's row says `Fs local`; `FailingWrite(BrokenPipe)` for an output that breaks |
| `Fs` | `MemFs(slots())` of `std::memfs`, its directory `root()`; the test's row has `Loopback` |
| `Fs`, what is to outlive a power cut | `every_cut`, `failing` and `disk_world` of `std::sim`, below |
| `Clock` | `SimClock(0)`: `sleep` moves it at once |
| `Log` | `Capture(&mut out, Info)`, or `Discard` |
| `Random` | `XoshiroRandom(Xoshiro::seed(1))` |
| `Net`, `Tasks` | `net_world(…)` and `world(…)` of `std::sim`: [tasks-and-network.md](tasks-and-network.md) |
| `Alloc` | a handler that counts or refuses: [memory.md](memory.md) |
| an effect of your own | a handler that plays a script |

- `main` installs handlers and calls one function, `run(…) -> ExitCode`, which does the rest. The tests call `run` as well: a loop or a wiring written again in a test proves only the copy. `run(…).code` is the exit status.
- A test's row lists what the test itself needs, `Alloc` and `Panic` nearly always.
- `with MemFs(slots());` as a statement holds to the end of the test. The value the block ends in is its answer, which takes `Panic`.
- Files written under `MemFs` or `net_world` are all of one age, whatever `sleep` the test's clock serves: between two writes, `with BlockingClock { sleep(Duration::MILLISECOND) }`, with `Sys` in the row (`weir doc std::memfs`).
- Compare a `Buf<u8>` as `assert_eq(&out[..], b"…")`. A type of your own needs `Debug` and `Eq` for `assert_eq`; `assert(x is Err(NotNumber(2)), "…")` needs neither.
- `assert_ok(r)` answers the value of an `Ok`; it takes an error that owns memory, which `expect` does not.
- Code that must panic: `expect_panic(|| f(0))` answers the message.
- Imports that only tests use stand with the others; there is no separate test module.
- One test: `weir test --filter name main.weir`. A test that ends `inconclusive` ran out of its million steps, and one that passes does not say how near it came: `weir test --native main.weir` has no limit, `--max-fuel 100000000` a higher one. Make the size of a buffer or a table a parameter, so that a test takes a small one.
- A file's `modified` is the device's time: `SimClock` and the clock of `net_world` do not move it. Between two writes that are to differ, `{ with BlockingClock; sleep(Duration::MILLISECOND) }` of `std::time`, with `Sys` in the test's row.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Dir, Fs};
use std::io::{BufWrite, FailingWrite, Write, read_line, write_fmt};
use std::log::{Capture, Log, Warn, warn};
use std::memfs::{MemFs, root};
use std::sim::{SimClock, SimStdin};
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
    with SimStdin(input, 0) { with BufWrite(&mut out) { assert_ok(double()) } };
    out
}

#[test]
fn doubles_each_line() with Alloc, Panic {
    assert_eq(&doubled(b"1\n-20\nx\n3")[..], b"2\n-40\n?\n6\n");
    assert(doubled(b"").is_empty(), "nothing in, nothing out")
}

#[test]
fn a_closed_output_ends_it() with Alloc, Panic {
    with SimStdin(b"1\n2\n", 0);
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

## What a power cut leaves

A write is on the disk once `sync` of its file has answered, or `close`, which syncs; a new name, or a `rename`, once `sync` of its directory has. `every_cut(make, run, check)` runs `run` once for each of its file operations, cuts the power there, and calls `check` once for each state the disk may then be in: every unsynced name and write lost, kept or torn. Nothing is drawn, so what passes is proved for that run. What `run` was told is durable goes in an `Atomic` outside the disk.

`disk_world` adds operations that fail, drawn from a seed, and starts the program again after each crash. It finds what `every_cut` cannot: a sync that failed, a program that starts again, reads the bytes, which are still readable, and builds on them. Without the call of `settle` below seed 32 loses a number that was acknowledged; without `dir.sync()` in `append`, or without the check of `sum`, the first test fails.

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
    for seed in 30..35 {
        let told = atomic(0usize);
        let disk = Disk { fail: 10, short: 0, full: 0, crash: 10 };
        disk_world(Draws::Seed(seed), disk, || {
            let dir = root().expect("a root");
            for _ in 0..20 { if start(&dir, &told).is_ok() { break } }
        })
    }
}
```

Keep `run` short, two or three operations of the store: the outcomes multiply with each file left unsynced. Run many seeds by `weir test --native`.
