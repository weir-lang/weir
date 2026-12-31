# Tasks, sockets, time

A program chooses one executor in `main` and installs it once. The code under it names an effect in its row, never the executor.

| Executor | Serves | Row of the code |
|---|---|---|
| `Pool(slots(), 4, atomic(false))` of `std::task` | tasks and the clock | `Tasks`, `Clock` |
| `Evented(slots(), 2, atomic(false))` of `std::net` | tasks, the clock, files and sockets, many connections on few threads | `Net` |
| `Blocking(slots(), 256, atomic(false))` of `std::net` | the same, a thread for each task that waits, at most so many | `Net` |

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
