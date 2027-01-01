# Tasks, sockets, time, files and programs on many threads

A program chooses one executor in `main` and installs it once. The code under it names an effect in its row, never the executor.

| Executor | Serves | Row of the code |
|---|---|---|
| `Pool(slots(), 4, atomic(false))` of `std::task` | tasks and the clock | `Tasks`, `Clock` |
| `Evented(slots(), 2, atomic(false))` of `std::net` | tasks, the clock, files and sockets, many connections on few threads | `Net` |
| `Blocking(slots(), 256, atomic(false))` of `std::net` | the same, a thread for each task that waits, at most so many | `Net` |

A program of files, or of other programs, needs none of these by itself: see "Files on many threads" and "Several programs at once". A loop that only computes is `std::parallel`'s.

`main` needs `Alloc, Reactor, Sys, Threads` for each, and `Lock` for a `Mutex`, `Join` or `Channel`. The `with` ends once every task has and answers its body's value, which takes `Panic` too. Read `weir doc std::net` or `weir doc std::task` for what is not here.

## Rules

- `spawn(|| …)` starts a task that lives until the executor ends. `with Scope(open()) { fork(|| …) }` waits for its own tasks: prefer it. `cancel_scope()` ends them where they wait.
- A task borrows what was declared before the `with`. A number or a `&T` of a loop is copied into it, and anything else made inside is moved, `fork(move(x) || …)`; `for j in &[&a, &b] { fork(|| j.set(1)) }` is refused, since the array ends with the loop (R-Escape). It may not assign it (R-Spawn): use an `Atomic` for an integer or `Bool`, a `Mutex` for anything else, or a `Join` for one result: `let sum = Join::new();`, `fork(|| sum.set(work()))`, `sum.join()`. A `Mutex` gives its value back by `m.with_lock(|v| replace(v, Buf::new()))`.
- A value a task owns is moved in: `fork(move(socket) || serve(socket))`.
- The closure of `with_lock` may not wait: copy what you need, then send.
- `std::sync::Channel` hands values from task to task: `ch.recv()` answers `None` once it is closed, `recv_timeout(d)` waits at most `d`.
- A handler installed around tasks is shared by them: declare it `: shared` and let it hold `&Atomic<…>` or `&Mutex<…>`, never a `mut` field.
- `accept` waits until a connection comes. `listener.shutdown()` ends it with an error, and the server's loop with it. `stop()` cancels every task where it waits.
- `recv` answers 0 at the end of the stream. `accept`, `connect`, `recv`, `send`, `recv_exact` and `send_all` take the instant they end at last, `until: Option<Instant>`, and answer `Err(TimedOut)` there: `None` for a test or an acceptor, `Some(Instant::after(LIMIT))`, bound to a local before the call, for a peer that may stop. Make one for a whole request, not one for each `recv`.
- Addresses are in `std::ip`: `SocketAddr::loopback(port)`, `SocketAddr::any(port)`, `SocketAddr::parse(text)`; `Socket::connect_host(name, port, until)` looks a name up.
- A map whose keys a client chooses is made with secret randomness, or one client can slow it for all. Make it in `main`, before the executor, and pass it in, `let map = with OsRandom([0; 256], 0) { HashMap::new_randomized() };`: `Random` in a row beside `Net` is refused. A test passes `HashMap::new()`.
- A task waits only on its own executor. R-Held, "may suspend on `Fs`, which is not its executor": under `Pool`, write `with Blocking;` of `std::fs` as the task's first line, never use the function's `Fs`. A helper with `Fork` in its row may start a task that computes, not one that waits: keep that `fork` where the scope is opened.
- A callback that waits is `f: fn(A) -> R`; under `F: Fn(A) -> R`, or in an iterator's `map`, nothing may wait. A function that itself sleeps or reads between two calls of `f` says `Clock local`, `Fs local`.
- A function that answers a value owning memory straight out of its `with Pool(…) { … }` has `Alloc {alloc: tail}` in its row; else S-Unwind, "bind the call that may abort before moving", which no binding cures.
- A `pub fn` that waits says `portable` after each effect it uses, `Alloc portable, Lock portable, Log portable, Net`; one that calls itself, `Alloc {alloc: tail} portable`. A row said often takes a name, `pub row World = Alloc portable, Log portable, Net;`, then `with World`. A `pub fn` that starts tasks needs more, `Alloc {alloc: tail} portable, Log portable, Net portable migrates cross inside(Alloc)`: what its tasks use must outlive the executor. Leave `pub` off where one module holds the server.
- What the server has to say goes to `info` and `warn` with `Log` in the row; `main` installs `ToStderr(Info)`.
- `weir run` serves a simulated network. To talk to the program from outside, build it.

## Work spread over tasks

```weir
use std::buf::{Buf};
use std::string::{println};
use std::task::{Pool, Scope, Tasks};

fn cost(n: u64) -> u64 {
    let steps = 0;
    while n > 1 {
        n = if n % 2 == 0 { n / 2 } else { n *% 3 +% 1 };
        steps +%= 1
    }
    steps
}

// The cost of each number, in their order. The tasks borrow `xs` and `out`, which stand outside
// the `with`; it ends once every task has.
fn costs(xs: &[u64]) -> Buf<u64> with Alloc, Lock, Panic, Tasks {
    let room: Buf<u64> = Buf::new();
    room.resize(xs.len(), 0);
    let out = mutex(room);
    with Scope(open()) {
        for &x in xs, i in 0.. {
            fork(|| {
                let c = cost(x);
                out.with_lock(|o| { o[i] = c })
            })
        }
    };
    out.with_lock(|o| replace(o, Buf::new()))
}

fn main() with Alloc, Lock, Panic, Reactor, Stdout, Sys, Threads {
    let all = with Pool(slots(), 4, atomic(false)) { costs(&[27, 97, 1]) };
    println(f"{all:?}")
}

//> [111, 118, 0]
//> outcome: value ()
//> trace:
```

## Files on many threads

`std::parallel::map` over the list of files: no executor, no channel, the answers in the order of the list. The item begins `with Blocking;`, since the `Fs` of the row around the loop may wait on an executor and is refused there (R-Envelope), so that row has `Sys portable`. The work on one file is a function over `Fs local`, which a test runs over `MemFs`.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Blocking, Dir, Fs, Walk, cwd};
use std::memfs::{MemFs, root};
use std::parallel::{Parallel, Threaded, map};
use std::scan::{count};
use std::string::{eprintln, println};
use std::test::{assert_eq, assert_ok};
use std::thread::{cpu_count};

// The files beneath `at` whose names end in `end`.
fn files(dir: &Dir, at: &[u8], end: &[u8]) -> Result<Buf<Buf<u8>>, ErrorKind> with Alloc, Fs local {
    let found: Buf<Buf<u8>> = Buf::new();
    let walk = Walk::new(at);
    while let Some(e) = walk.next(dir)? {
        if e.kind.is_file() && e.path.ends_with(end) { found.push(Buf::from_slice(e.path)) }
    };
    Ok(found)
}

// The work on one file. It names `Fs`, so a test runs it over files in memory.
fn lines(dir: &Dir, path: &[u8]) -> Result<usize, ErrorKind> with Alloc, Fs local {
    Ok(count(&dir.read_all(path)?, 0, b'\n'))
}

// The answers are in the order of `paths`, however many threads there are.
fn all_lines(dir: &Dir, paths: &[Buf<u8>]) -> Buf<Result<usize, ErrorKind>> with
    Alloc portable,
    Panic,
    Parallel,
    Sys portable,
{
    map(paths.len(), |i| {
        with Blocking;
        match paths.get(i) {
            Some(path) => lines(dir, path),
            None => Err(NotFound),
        }
    })
}

fn main() -> ExitCode with Alloc, Panic, Stderr, Stdout, Sys, Threads {
    with Blocking;
    with Threaded(atomic(cpu_count()));
    let dir = cwd().expect("a working directory");
    let paths = files(&dir, b".", b".md").expect("the files listed");
    let status = ExitCode::SUCCESS;
    // A thousand at a time, so that the first answers show before the last file is read.
    for some in paths.chunks(1000) {
        for path in some, n in &all_lines(&dir, some) {
            match n {
                Ok(n) => println(f"{n} {path}"),
                Err(e) => {
                    eprintln(f"{path}: {e}");
                    status = ExitCode::FAILURE
                },
            }
        }
    };
    status
}

#[test]
fn counts_lines() with Alloc, Loopback, Panic {
    with MemFs(slots());
    let dir = root().expect("a root");
    dir.create_dir_all(b"docs/old").expect("docs");
    dir.write_all(b"docs/old/a.md", b"1\n2\n").expect("a written");
    dir.write_all(b"docs/b.txt", b"1\n").expect("b written");
    let found = assert_ok(files(&dir, b"docs", b".md"));
    assert_eq(lines(&dir, &found[0]), Ok(2));
    assert_eq(found.len(), 1);
    assert_eq(&found[0][..], b"docs/old/a.md")
}
//> outcome: exit 0
//> trace:
```

To search while the walk still finds files: tasks under a `Pool`, each with `with Blocking;` first, and two `Channel`s, one of paths, some tens to a message, one of what was found. For sockets and files together, `Evented` and `Net` in the row, with no `Blocking`.

## Several programs at once

A task that waits for a child holds its thread: a `Pool` of `jobs` threads runs `jobs` children. Each task installs its own two handlers.

```weir
use std::buf::{Buf};
use std::command::{Blocking, Command, ExitStatus, Program, search_path};
use std::device::{OPEN_CREATE, OPEN_WRITE, op_close, op_openat, op_write_at, sys_run};
use std::error::{ErrorKind};
use std::fs;
use std::fs::{Dir, cwd};
use std::string::{println};
use std::task::{Pool, Scope};

// Runs `cc -c FILE` for each of `files`, at most `jobs` at once: how each ended, in their order.
fn compile(
    cc: &Program,
    dir: &Dir,
    files: &[&[u8]],
    jobs: usize,
) -> Buf<Result<ExitStatus, ErrorKind>> with Alloc, Lock, Panic, Reactor, Sys, Threads {
    let room: Buf<Result<ExitStatus, ErrorKind>> = Buf::new();
    room.resize(files.len(), Err(Interrupted));
    let ends = mutex(room);
    with Pool(slots(), jobs, atomic(false)) {
        with Scope(open());
        for &file in files, i in 0.. {
            fork(|| {
                with fs::Blocking;
                with Blocking;
                let ran = Command::new(b"cc").args(&[b"-c", file]).output(cc, dir, 1 << 16, None);
                let end = ran.map(|o| o.status);
                ends.with_lock(|all| { all[i] = end })
            })
        }
    };
    ends.with_lock(|all| replace(all, Buf::new()))
}

fn main() with Alloc, Lock, Panic, Reactor, Stdout, Sys, Threads {
    with fs::Blocking;
    with Blocking;
    let dir = cwd().expect("a directory");
    dir.mkdir(b"bin").expect("a directory of programs");
    make(&dir);
    let cc = search_path().expect("a search path").find(b"cc").expect("cc on PATH");
    println(f"{compile(&cc, &dir, &[b"a.c", b"b.c", b"c.c"], 2):?}")
}

// A compiler for this example: under `weir run` a program is a script of the simulated device.
fn make(dir: &Dir) with Sys {
    if let Ok(f) = sys_run(op_openat(dir.fd(), b"bin/cc", OPEN_WRITE | OPEN_CREATE, 0o755)) {
        let _ = sys_run(op_write_at(&f, b"#!sim\nout ok\nexit 1\n", 0));
        let _ = sys_run(op_close(f));
    }
}
//> [Ok(Code(1)), Ok(Code(1)), Ok(Code(1))]
//> outcome: value ()
//> trace:
```

Under `weir run` a program is a script of the simulated device, which `main` writes here; a real program has only `search_path`. What a child wrote leaves its `Output` by a pattern, `Ok(Output { stdout, .. }) => stdout`.

## A server and its test

One task a connection, a limit on silence, an end that a client asks for. The test runs server and clients in one simulated world: no real socket, no real time, the same order of events for the same seed.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::io::{ReadBuffer};
use std::log::{Discard, Info, Log, ToStderr, info};
use std::ip::{SocketAddr};
use std::net::{Evented, Listener, Net, Shutdown, Socket};
use std::sim::{Draws, Network, net_world};
use std::string::{String, eprintln};
use std::task::{Join, Scope};
use std::test::{assert_eq};
use std::time::{Duration, Instant};

// How long a client has to send a line and take its answer.
const LIMIT: Duration = Duration::from_secs(60);

// What every task of the server shares, by `&`.
struct Server {
    listener: Listener,
    words: Atomic<u64>,
}

impl Server {
    fn bind(addr: SocketAddr) -> Result<Server, ErrorKind> with Net {
        Ok(Server { listener: Listener::bind(addr, 128)?, words: atomic(0) })
    }

    // One task a connection. Ends once the listener is shut down and every task has ended; a plain
    // `accept` would end it the first time the process is out of descriptors.
    fn serve(&self) with Alloc, Log, Net {
        with Scope(open());
        while let Ok(socket) = self.listener.accept_retrying(None) {
            fork(move(socket) || {
                if let Err(e) = self.answer(&socket) { info(f"connection: {e}") }
            })
        }
    }

    // A `recv` may bring half a line or several; `ReadBuffer` keeps what is not yet read. A line of
    // more than 4096 bytes is `Err(TooLong)`. A client has `LIMIT` to send each line and take its
    // answer, however slowly the bytes come.
    fn answer(&self, socket: &Socket) -> Result<Unit, ErrorKind> with Alloc, Net {
        let reader = ReadBuffer::new();
        loop {
            let until = Some(Instant::after(LIMIT));
            let Some(line) = reader.next_line(|b| socket.recv(b, until))? else { return Ok(()) };
            let text = line.trim();
            if text == b"quit" { return self.listener.shutdown() };
            let count = text.split(b' ').filter(|w| !w.is_empty()).count();
            let _ = self.words.fetch_add(u64::from(count), SeqCst);
            socket.send_all(String::from_fmt(f"{count}\n").as_bytes(), until)?
        }
    }
}

// `with Evented` answers its body's value, which takes `Panic`.
fn main() -> ExitCode with Alloc, Panic, Reactor, Stderr, Sys, Threads {
    with ToStderr(Info);
    let served = with Evented(slots(), 2, atomic(false)) {
        match Server::bind(SocketAddr::loopback(7000)) {
            Ok(server) => {
                server.serve();
                Ok(())
            },
            Err(e) => Err(e),
        }
    };
    if let Err(e) = served {
        eprintln(f"words: {e}");
        return ExitCode::FAILURE
    };
    ExitCode::SUCCESS
}

// What a client that sends `text` is answered, its writing end closed after it.
fn talk(addr: SocketAddr, text: &[u8]) -> Buf<u8> with Alloc, Net, Panic {
    let socket = Socket::connect(addr, None).expect("a connection");
    socket.send_all(text, None).expect("the text sent");
    socket.shutdown(Write).expect("the end sent");
    let got: Buf<u8> = Buf::new();
    let b = [0u8; 64];
    loop {
        let n = socket.recv(&mut b, None).expect("an answer");
        if n == 0 { return got };
        got.extend_from_slice(&b[..n])
    }
}

// Server and clients in one simulated world, whose clock, order of events and short or failed
// operations are drawn from a seed: the same run each time.
#[test]
fn answers_two_clients_and_quits() with Alloc, Lock, Loopback, Panic {
    for seed in 0..10 {
        let net = Network { fail: 0, short: 50, latency: 1000, cut: 0 };
        net_world(0, Draws::Seed(seed), net, || {
            with Discard;
            let addr = SocketAddr::loopback(7000);
            let server = Server::bind(addr).expect("a listener");
            let (one, two) = (Join::new(), Join::new());
            with Scope(open());
            fork(|| server.serve());
            fork(|| one.set(talk(addr, b"a b\nc\n")));
            fork(|| two.set(talk(addr, b"\n")));
            assert_eq(&one.join()[..], b"2\n1\n");
            assert_eq(&two.join()[..], b"0\n");
            talk(addr, b"quit\n");
            assert_eq(server.words.load(SeqCst), 3)
        })
    }
}
```

`weir test --explore main.weir` with `Draws::Search(1)` in place of `Draws::Seed(seed)` runs every order of events with at most one failed or short operation or preempted task, and names the first path that breaks an assertion.
