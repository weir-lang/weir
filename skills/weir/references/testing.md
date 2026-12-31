# Testing code that reads, writes, waits or connects

The code names the effect; the test installs a handler that answers from memory. So keep the root's effects out of the code to test: `main` alone names `Sys` or `Stdout`, and hands on a `Dir`, or installs `StdoutWrite` around code whose row says `Write`.

| The code's row | In a test |
|---|---|
| `Stdin` | `SimStdin(b"one\ntwo\n", 0)` of `std::sim` |
| `Write` | `BufWrite(&mut out)`, beside files only where the code's row says `Fs local`; `FailingWrite(BrokenPipe)` for an output that breaks |
| `Fs` | `MemFs(slots())` of `std::memfs`, its directory `root()`; the test's row has `Loopback` |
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
- One test: `weir test --filter name main.weir`. A test that ends `inconclusive` ran out of steps: `weir test --native main.weir`, or `--max-fuel 100000000`.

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
