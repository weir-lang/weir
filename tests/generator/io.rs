//! Random Core W programs over the completion-I/O constructs landed since decision 1760 (the
//! I/O mode, `WEIR_GEN_IO`): a `cross` executor handler with a `Slots` table whose `linear` and
//! `once` clauses submit device ops (`op_listen`, `op_connect`, `op_accept`, `op_send`,
//! `op_recv`, `op_close`, `op_timeout`, now and then `op_park_timeout` on a key another task
//! wakes or stops) and whose `finally` drains it, under the root's
//! `Loopback` (the drain choosing each completion: `slot_reap`, `slot_reap_at`, `slot_fail_at`,
//! `slot_short_at`, `slot_cancel_all`, decisions 1760–1761) or `Reactor` (the explorer's
//! `device` choices; the same program but for the root capability and the drain built-ins only
//! `Loopback` takes); tasks that listen, connect, accept, send, receive and close with every `Fd`
//! closed on every path (guards, error arms, a move list handing a connection to its own task);
//! frames from a pool over an arena for a suspending recursion and for a nursery's deferred
//! children (decision 1781); closure literals with capability parameters handed to a
//! recursive call (decision 1780); and file tasks under an executor whose clauses submit file
//! ops beneath shared directory and path fields, beside `sys_run(op_getrandom)` and
//! `sys_run_in` (`files`). Every decision is drawn from a [`Source`], and every draw is made
//! whichever root was drawn, so the seed with the other root gives the same program over the
//! other device.

use super::{SPAN_BLOCK, SPAN_HELPER, SPAN_STMT, Source};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Root {
    Loopback,
    Reactor,
}

impl Root {
    /// `main`'s binder for it.
    fn cap(self) -> &'static str {
        match self {
            Root::Loopback => "lb",
            Root::Reactor => "rx",
        }
    }

    fn effect(self) -> &'static str {
        match self {
            Root::Loopback => "Loopback",
            Root::Reactor => "Reactor",
        }
    }
}

/// Which entry `slot_enabled` counts a `Loopback` drain completes: the oldest, the newest, or
/// either by `coin()`.
#[derive(Clone, Copy, Debug)]
enum Idx {
    Oldest,
    Newest,
    Coin,
    /// A negative index, which completes nothing and answers 0 (only at one step: a drain
    /// that always misses never ends).
    Negative,
}

impl Idx {
    fn code(self) -> &'static str {
        match self {
            Idx::Oldest => "0",
            Idx::Newest => "n -% 1",
            Idx::Coin => "if coin() { 0 } else { n -% 1 }",
            Idx::Negative => "0 -% 1",
        }
    }
}

/// One completion of the drain.
#[derive(Clone, Copy, Debug)]
enum Act {
    Reap,
    ReapAt(Idx),
    FailAt(Idx, i64),
    ShortAt(Idx, i64),
    /// `slot_cancel_all`, then the entry at the index completes (a cancelled `once` op is
    /// enabled).
    CancelAll(Idx),
}

impl Act {
    /// The `Int` the completion answers, under `root`; `dev_slip` writes a `Loopback`-only
    /// built-in under `Reactor` too (R-Device).
    fn code(self, root: Root, dev_slip: bool) -> String {
        let c = root.cap();
        if root == Root::Reactor && !dev_slip {
            return match self {
                Act::CancelAll(_) => {
                    format!("{{ slot_cancel_all[{c}](self.s); slot_reap[{c}](self.s) }}")
                }
                _ => format!("slot_reap[{c}](self.s)"),
            };
        }
        match self {
            Act::Reap => format!("slot_reap[{c}](self.s)"),
            Act::ReapAt(i) => format!("slot_reap_at[{c}](self.s, {})", i.code()),
            Act::FailAt(i, e) => format!("slot_fail_at[{c}](self.s, {}, {e})", i.code()),
            Act::ShortAt(i, r) => format!("slot_short_at[{c}](self.s, {}, {r})", i.code()),
            Act::CancelAll(i) => format!(
                "{{ slot_cancel_all[{c}](self.s); slot_reap_at[{c}](self.s, {}) }}",
                i.code()
            ),
        }
    }
}

/// Source text under construction, one line at a time at an indentation depth.
#[derive(Default)]
struct Code {
    s: String,
    d: usize,
}

impl Code {
    fn line(&mut self, t: &str) {
        for _ in 0..self.d {
            self.s.push_str("    ");
        }
        self.s.push_str(t);
        self.s.push('\n');
    }

    /// A line opening a block.
    fn open(&mut self, t: &str) {
        self.line(t);
        self.d += 1;
    }

    /// A line closing a block.
    fn close(&mut self, t: &str) {
        self.d -= 1;
        self.line(t);
    }
}

/// How a server task serves one accepted connection.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Serve {
    /// In the server task itself, reporting into `got`.
    Inline,
    /// By a call to a helper that takes the `Fd`.
    Call,
    /// By a task of its own that the `Fd` moves into (`move(c on_abort { … })`).
    Handoff,
    /// In the server task, receiving through a suspending recursion over borrows of the `Fd`
    /// and buffer whose frames come from the section's `Alloc` (R-FrameAlloc; under a `strict`
    /// handler it holds a non-portable token across a migration point, R-Migrate).
    Pump(usize),
}

/// One client task's exchange.
struct Client {
    /// Naps (an `op_timeout`) before connecting.
    nap: Option<i64>,
    send: usize,
    /// Receives a reply of this size before closing.
    recv: Option<usize>,
}

/// One accepted connection's service.
struct Conn {
    serve: Serve,
    size: usize,
    /// A second `recv` (the rest, or end of stream).
    again: bool,
    /// Echoes what it received.
    reply: bool,
}

/// A task timed-parking on a key (`op_park_timeout`) and what another task does to the key.
#[derive(Clone, Copy)]
struct Park {
    ns: i64,
    waker: ParkWaker,
}

#[derive(Clone, Copy)]
enum ParkWaker {
    /// Wakes it at once, which may come before the park, while it is in flight, or after.
    Wake,
    /// Wakes it after an `op_timeout`, which the device may complete before or after the park.
    NapThenWake,
    /// Requests its cancel (`slot_cancel`).
    Stop,
}

struct Gen<S> {
    rng: S,
    sloppy: f64,
    root: Root,
    /// `main` takes the root's `Threads` (a drain runs on `par` threads).
    threads: bool,
    /// `main` takes the root's `Reactor` beside its `Loopback` (a mixed table).
    mixed: bool,
    fresh: usize,
    /// The `fetch_*` the current `net` section folds its results into `got` with: `fetch_add`,
    /// or a bitwise one (decision 3883); one op per section, so the tasks' updates commute.
    got_op: &'static str,
    /// Declarations and functions, in order.
    items: Vec<String>,
}

/// Generates one program of the I/O mode, every decision drawn from `src`.
pub fn generate_io<S: Source>(mut src: S) -> String {
    let root = if src.chance(0.5) {
        Root::Reactor
    } else {
        Root::Loopback
    };
    let sloppy = src.pick(&[0.0, 0.0, 0.05, 0.15]);
    let mut g = Gen {
        rng: src,
        sloppy,
        root,
        threads: false,
        mixed: false,
        fresh: 0,
        got_op: "fetch_add",
        items: Vec::new(),
    };
    crate::common::unused::drop_unused_caps(g.program())
}

impl<S: Source> Gen<S> {
    fn chance(&mut self, p: f64) -> bool {
        self.rng.chance(p)
    }

    fn below(&mut self, n: usize) -> usize {
        self.rng.below(n)
    }

    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        self.rng.pick(xs)
    }

    /// A deliberate mistake, at the program's `sloppy` rate, to probe the checker's boundary.
    fn slip(&mut self) -> bool {
        let p = self.sloppy;
        self.rng.chance(p)
    }

    fn fresh(&mut self, p: &str) -> String {
        self.fresh += 1;
        format!("{p}{}", self.fresh)
    }

    fn program(&mut self) -> String {
        // One section leads; each other joins it now and then (their paths multiply).
        let lead = self.rng.weighted(&[5, 2, 2]);
        let mut with = [false; 3];
        for (i, w) in with.iter_mut().enumerate() {
            *w = self.chance(0.15) || i == lead;
        }
        let [net, frames, closures] = with;
        let mut calls = Vec::new();
        let mut sections = Vec::new();
        if net {
            self.rng.span_start(SPAN_HELPER);
            calls.push(self.net());
            self.rng.span_end();
            sections.push("net");
        }
        if frames {
            self.rng.span_start(SPAN_HELPER);
            calls.push(self.frames());
            self.rng.span_end();
            sections.push("frames");
        }
        if closures {
            self.rng.span_start(SPAN_HELPER);
            calls.push(self.closures());
            self.rng.span_end();
            sections.push("closures");
        }
        // Drawn after the others, so a program without it is the one they drew.
        let files = self.chance(0.3);
        if files {
            self.rng.span_start(SPAN_HELPER);
            calls.push(self.files());
            self.rng.span_end();
            sections.push("files");
        }
        let mut src = format!(
            "// io mode: root {}, sections [{}], sloppy {}\n",
            self.root.effect(),
            sections.join(", "),
            self.sloppy
        );
        for item in &self.items {
            src.push_str(item);
            src.push('\n');
        }
        let th = format!(
            "{}{}",
            if self.mixed { ", rx: Reactor" } else { "" },
            if self.threads { ", th: Threads" } else { "" }
        );
        let caps = match net || files {
            true => format!("{}: {}{th}, al: Alloc", self.root.cap(), self.root.effect()),
            false => "al: Alloc".to_string(),
        };
        let caps = if files {
            format!("{caps}, sy: Sys")
        } else {
            caps
        };
        let mut c = Code::default();
        c.open(&format!("fn main[{caps}]() -> Int {{"));
        let mut sum = Vec::new();
        for (i, call) in calls.iter().enumerate() {
            c.line(&format!("let v{i} = {call};"));
            sum.push(format!(
                "v{i} *% {}",
                [1_i64, 1_000_000, 1_000_000_000, 1_000_000_000_000][i]
            ));
        }
        c.line(&sum.join(" +% "));
        c.close("}");
        src.push_str(&c.s);
        src
    }

    // ------------------------------------------------------------ net

    /// The executor, its tasks and the function running them; answers the call.
    fn net(&mut self) -> String {
        let root = self.root;
        let rc = root.cap();
        let k = self.fresh("");
        let port = 18400 + self.below(64) as i64;
        // Each op's declared kind and its clause's: a `once` op may have a `linear` clause.
        let mut kinds = Vec::new();
        // Under a mixed table (`Loopback` drawn, and `mixed`), which ops submit with `Reactor`.
        let mut subs = Vec::new();
        for (op, lin) in [
            ("listen", false),
            ("connect", false),
            ("accept", false),
            ("send", false),
            ("recv", false),
            ("nap", false),
            ("close", true),
        ] {
            let decl_once = if lin {
                self.chance(0.04)
            } else {
                self.chance(0.92)
            };
            let clause_once = decl_once && self.chance(0.85);
            subs.push(self.chance(0.5));
            kinds.push((
                op,
                if decl_once { "once" } else { "linear" },
                if clause_once { "once" } else { "linear" },
            ));
        }
        // A `Loopback` executor that also holds the root's `Reactor` and submits some ops with
        // it: the drain's `Loopback` built-ins complete entries of both.
        let mixed = self.chance(0.12) && root == Root::Loopback;
        self.mixed |= mixed;
        let mx = if mixed { ", rx: Reactor" } else { "" };
        let any_once = kinds.iter().any(|&(_, _, c)| c == "once");
        let slots = if any_once || self.chance(0.5) {
            "once"
        } else {
            "linear"
        };
        // The drain runs on `par` threads (two race for each completion: a `slot_reap_at` index
        // may name an entry another thread completed meanwhile), which only a `strict`
        // handler's suspensions allow (R-Par).
        let par = self.chance(0.2).then(|| 1 + usize::from(self.chance(0.3)));
        let is_strict = self.chance(0.3) || par.is_some();
        let strict = if is_strict { " strict" } else { "" };
        // A recursion in a task holds its frames' `Alloc`, not portable, across suspensions a
        // `strict` handler may migrate (R-Migrate): under one only a slip writes it.
        let recur = !is_strict || self.slip();
        let th = if par.is_some() { ", th: Threads" } else { "" };
        self.threads |= par.is_some();
        // Rare: the native runtime does not run `op_park_timeout` yet (systems.md §27.10 step 2).
        let park = self.chance(0.06).then(|| Park {
            ns: self.pick(&[0, 1, 5, 100]),
            waker: match self.rng.weighted(&[3, 1, 1]) {
                0 => ParkWaker::Wake,
                1 => ParkWaker::NapThenWake,
                _ => ParkWaker::Stop,
            },
        });
        let kind = |op: &str| kinds.iter().find(|&&(o, _, _)| o == op).expect("op");
        let sig = [
            ("listen", "at: &Slice u8, backlog: Int", "Result<Fd, Int>"),
            ("connect", "at: &Slice u8", "Result<Fd, Int>"),
            ("accept", "l: &Fd", "Result<Fd, Int>"),
            ("send", "c: &Fd, b: &Slice u8", "Result<usize, Int>"),
            ("recv", "c: &Fd, b: &mut Slice u8", "Result<usize, Int>"),
            ("nap", "ns: Int", "Unit"),
            ("close", "fd: Fd", "Result<Unit, Int>"),
        ];
        let dev = [
            ("listen", "op_listen(at, backlog, 0)"),
            ("connect", "op_connect(at, 9223372036854775807)"),
            ("accept", "op_accept(l, 9223372036854775807)"),
            ("send", "op_send(c, b, 9223372036854775807)"),
            ("recv", "op_recv(c, b, 9223372036854775807)"),
            ("nap", "op_timeout(ns)"),
            ("close", "op_close(fd)"),
        ];
        let eff = format!("Net{k}");
        let mut c = Code::default();
        c.open(&format!("effect {eff} {{"));
        c.line("tail op waker() -> Waker;");
        for &(op, params, ret) in &sig {
            c.line(&format!(
                "{} op {op}(w: Waker, {params}) -> {ret};",
                kind(op).1
            ));
        }
        c.line("tail op stop(w: Waker) -> Unit;");
        if park.is_some() {
            c.line("once op park(w: Waker, ns: Int) -> Bool;");
            c.line("tail op wake(w: Waker) -> Bool;");
        }
        c.line("tail op spawn(f: held fn() -> Unit) -> Unit;");
        c.close("}");
        let hname = format!("Ex{k}");
        c.open(&format!(
            "handler {hname}[{rc}: {}{mx}{th}](s: Slots[Unit, {slots}], log: &Atomic[Int]) for {eff} shared{strict} cross {{",
            root.effect()
        ));
        c.line("tail waker() { slot_new(self.s) }");
        for ((&(op, params, _), &(_, o)), &sub_rx) in sig.iter().zip(&dev).zip(&subs) {
            let sc = if mixed && sub_rx { "rx" } else { rc };
            // A slip has a byte op's clause lend the device a buffer of its own, which dies
            // when the clause returns with the op in flight (R-Device: an op borrows only the
            // clause's borrow parameters).
            let (pre, o) = match op {
                "send" | "recv" if self.slip() => (
                    "let t = array_repeat(0u8, 2); ",
                    if op == "send" {
                        "op_send(c, array_view(&t), 9223372036854775807)"
                    } else {
                        "op_recv(c, array_view_mut(&mut t), 9223372036854775807)"
                    },
                ),
                _ => ("", o),
            };
            c.line(&format!(
                "{} {op}(w: Waker, {params}) cont k {{ {pre}slot_submit[{sc}](self.s, w, k, {o}) }}",
                kind(op).2
            ));
        }
        // R-Par clause 11: the table built-ins that complete entries are `finally`'s.
        if self.slip() {
            c.line(&format!(
                "tail stop(w: Waker) {{ slot_cancel[{rc}](self.s, w); let z = slot_reap[{rc}](self.s); () }}"
            ));
        } else {
            c.line(&format!(
                "tail stop(w: Waker) {{ slot_cancel[{rc}](self.s, w) }}"
            ));
        }
        c.line("tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }");
        if park.is_some() {
            // A `linear` table takes a `linear` clause of the `once` op (R-Device clause 2).
            let pk = if slots == "once" { "once" } else { "linear" };
            c.line(&format!(
                "{pk} park(w: Waker, ns: Int) cont k {{ slot_submit[{rc}](self.s, w, k, op_park_timeout(ns)) }}"
            ));
            c.line("tail wake(w: Waker) { slot_wake(self.s, w) }");
        }
        self.drain(&mut c, par, &[]);
        c.close("}");
        self.items.push(c.s);
        if !self.items.iter().any(|i| i.starts_with("fn code(")) {
            self.items.push(
                "fn code(r: Result<usize, Int>) -> Int {\n    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }\n}\n"
                    .into(),
            );
        }

        // The tasks: one server, whose clients it spawns once it listens.
        let clients = 1 + usize::from(self.chance(0.15));
        let mut cls = Vec::new();
        for _ in 0..clients {
            self.rng.span_start(SPAN_STMT);
            let nap = self.chance(0.25).then(|| self.pick(&[0, 1, 5]));
            let send = self.pick(&[1, 2, 4]);
            let recv = self.chance(0.5).then(|| self.pick(&[1, 2, 4]));
            cls.push(Client { nap, send, recv });
            self.rng.span_end();
        }
        let mut conns = Vec::new();
        for cl in &cls {
            self.rng.span_start(SPAN_STMT);
            let serve = match self.rng.weighted(&[3, 1, 2, if recur { 2 } else { 0 }]) {
                0 => Serve::Inline,
                1 => Serve::Call,
                2 => Serve::Handoff,
                _ => Serve::Pump(1 + self.below(3)),
            };
            let size = self.pick(&[1, 2, 4]);
            // A second `recv` while the client waits for a reply deadlocks the pair: only a
            // `Loopback` drain's cancel ends it, so it is rare.
            let again = self.chance(if cl.recv.is_some() { 0.05 } else { 0.4 });
            let reply = self.chance(0.5);
            conns.push(Conn {
                serve,
                size,
                again,
                reply,
            });
            self.rng.span_end();
        }
        let stop = self.chance(0.25);
        // The canceller naps first, so its request may come after the completion.
        let stop_nap = self.chance(0.4);
        let backlog = self.pick(&[1, 4]);
        // A slip has the first connection, served inline, receive into a buffer of the body's,
        // which tasks on other threads share (R-Spawn), lent to the device while the `recv` is
        // in flight (R-Device), and another task read it meanwhile.
        let body_buf = self.slip() && conns[0].serve == Serve::Inline;
        // The server accepts through a suspending recursion over a borrow of its listener,
        // handing each connection to a task of its own (frames from the section's `Alloc`).
        let acc_rec = self.chance(0.25) && recur;
        // A slip has a task the server spawns accept on its listener, a borrow of the outer
        // task's that the inner one may outlive (R-Escape).
        let acc_slip = self.slip();

        let f = format!("net{k}");
        let mut c = Code::default();
        c.open(&format!(
            "fn {f}[{rc}: {}{mx}{th}, al: Alloc]() -> Int {{",
            root.effect()
        ));
        self.got_op =
            ["fetch_add", "fetch_xor", "fetch_or", "fetch_max"][self.rng.weighted(&[4, 1, 1, 1])];
        c.line("let got = atomic(0);");
        c.line("let log = atomic(0);");
        if body_buf {
            c.line(&format!("let shb = array_repeat(0u8, {});", conns[0].size));
        }
        let thc = format!(
            "{}{}",
            if mixed { ", rx" } else { "" },
            if par.is_some() { ", th" } else { "" }
        );
        c.open(&format!(
            "with ex = {hname}[{rc}{thc}](slots[al](), &log) {{"
        ));
        if stop {
            c.line("let wr = ex.waker();");
        }
        if let Some(p) = park {
            // One task parks on a key another task wakes, wakes after a nap, or stops: each
            // answer is the program's (R-Device clause 6).
            let op = self.got_op;
            c.line("let pw = ex.waker();");
            c.line(&format!(
                "ex.spawn(|| -> Unit {{ let pk = ex.park(pw, {}); let po = {op}(&got, if pk {{ 7 }} else {{ 3 }}, SeqCst); () }});",
                p.ns
            ));
            let other = match p.waker {
                ParkWaker::Wake => format!(
                    "let pv = ex.wake(pw); let pq = {op}(&got, if pv {{ 70 }} else {{ 30 }}, SeqCst); ()"
                ),
                ParkWaker::NapThenWake => format!(
                    "ex.nap(ex.waker(), 1); let pv = ex.wake(pw); let pq = {op}(&got, if pv {{ 70 }} else {{ 30 }}, SeqCst); ()"
                ),
                ParkWaker::Stop => "ex.stop(pw)".to_string(),
            };
            c.line(&format!("ex.spawn(|| -> Unit {{ {other} }});"));
        }
        c.open("ex.spawn(|| -> Unit {");
        c.open(&format!(
            "match ex.listen(ex.waker(), {}, {backlog}) {{",
            record(port)
        ));
        c.open("Ok(l) => {");
        for cl in &cls {
            self.client(&mut c, cl, port);
        }
        if stop {
            let nap = if stop_nap {
                "ex.nap(ex.waker(), 2); "
            } else {
                ""
            };
            c.line(&format!(
                "ex.spawn(|| -> Unit {{ {nap}ex.stop(wr); event(\"stop\") }});"
            ));
        }
        if acc_slip {
            c.line("ex.spawn(|| -> Unit { match ex.accept(ex.waker(), &l) { Ok(sc) => { ex.close(ex.waker(), sc); () }, Err(se) => () } });");
        }
        if acc_rec {
            let f = self.acceptor(&eff, &conns[0]);
            let t = self.fresh("t");
            let g = self.guard(&["l".to_string()]);
            c.line(&format!("let {t} = {f}[ex, al](&l, {}){g};", conns.len()));
            let o = self.fresh("o");
            let op = self.got_op;
            c.line(&format!("let {o} = {op}(&got, {t} *% 1000, SeqCst);"));
            self.close_all(&mut c, &["l".to_string()]);
        } else {
            self.accepts(&mut c, &eff, &conns, 0, stop, body_buf);
        }
        c.line("()");
        c.close("},");
        c.line("Err(e) => event(\"listen failed\")");
        c.close("}");
        c.close("});");
        if body_buf {
            c.line("ex.spawn(|| -> Unit { match byte_get(array_view(&shb), 0) { Some(x) => event(\"peek\"), None => event(\"peek none\") } });");
        }
        c.line("()");
        c.close("};");
        c.line("atomic_load(&got, SeqCst) +% atomic_load(&log, SeqCst) *% 1000");
        c.close("}");
        self.items.push(c.s);
        format!("{f}[{rc}{thc}, al]()")
    }

    /// The handler's `finally`: `pre`'s lines, then runs ready tasks, completes in-flight
    /// entries as the drawn policy says, and under `Loopback` cancels and drains a deadlocked
    /// table.
    fn drain(&mut self, c: &mut Code, par: Option<usize>, pre: &[String]) {
        let root = self.root;
        let rc = root.cap();
        let idx = |g: &mut Self| [Idx::Oldest, Idx::Newest, Idx::Coin][g.rng.weighted(&[3, 3, 1])];
        let act = |g: &mut Self| match g.rng.weighted(&[2, 4, 2, 2, 1]) {
            0 => Act::Reap,
            1 => Act::ReapAt(idx(g)),
            2 => {
                let i = idx(g);
                Act::FailAt(i, g.pick(&[104, 111, 32]))
            }
            3 => {
                let i = idx(g);
                Act::ShortAt(i, g.pick(&[0, 1, 2, 5]))
            }
            _ => Act::CancelAll(idx(g)),
        };
        let default = act(self);
        let mut special = Vec::new();
        for _ in 0..self.below(3) {
            let at = self.below(6);
            let a = match self.chance(0.15) {
                true => Act::ReapAt(Idx::Negative),
                false => act(self),
            };
            special.push((at, a));
        }
        let probe = self.chance(0.3);
        let dev_slip = self.slip();
        c.open("finally {");
        for l in pre {
            c.line(l);
        }
        if !special.is_empty() {
            c.line("let step = atomic(0);");
        }
        if let Some(w) = par {
            c.open(&format!("par[th] i in 0..{w} {{"));
        }
        c.open("loop {");
        c.open("if slot_next(self.s) {");
        c.line("let k = slot_take(self.s);");
        c.line("resume k(());");
        c.line("slot_done(self.s)");
        c.close("} else if slot_inflight(self.s) > 0 {");
        c.d += 1;
        let lb = root == Root::Loopback || dev_slip;
        if lb {
            c.line(&format!("let n = slot_enabled[{rc}](self.s);"));
            c.open("if n > 0 {");
        }
        let mut a = String::new();
        if special.is_empty() {
            a.push_str(&default.code(root, dev_slip));
        } else {
            c.line("let st = fetch_add(&step, 1, SeqCst);");
            for (at, s) in &special {
                a.push_str(&format!(
                    "if st == {at} {{ {} }} else ",
                    s.code(root, dev_slip)
                ));
            }
            a.push_str(&format!("{{ {} }}", default.code(root, dev_slip)));
        }
        c.line(&format!("let a = {a};"));
        c.line("let m = fetch_add(self.log, 1 -% a, SeqCst);");
        if probe && lb {
            // An index at the count completes nothing and answers 0 (R-Device clause 11).
            c.line(&format!("let z = slot_reap_at[{rc}](self.s, n);"));
            c.line("let mz = fetch_add(self.log, z *% 100, SeqCst);");
        }
        c.line("()");
        if lb {
            c.close("} else {");
            c.d += 1;
            c.line(&format!("slot_cancel_all[{rc}](self.s);"));
            c.line(&format!("let r = slot_reap[{rc}](self.s);"));
            c.line("()");
            c.close("}");
        }
        c.close("} else {");
        c.d += 1;
        c.line("break");
        c.close("}");
        c.close("};");
        if par.is_some() {
            c.close("};");
        }
        c.line("slot_drop(self.s)");
        c.close("}");
    }

    /// ` on_abort { … }` closing `owned` newest first, or nothing when none is owned; a slip
    /// leaves the guard out, so an abort leaks them.
    fn guard(&mut self, owned: &[String]) -> String {
        if owned.is_empty() || self.slip() {
            return String::new();
        }
        let closes: Vec<String> = (owned.iter().rev())
            .map(|fd| format!("ex.close(ex.waker(), {fd})"))
            .collect();
        format!(" on_abort {{ {}; () }}", closes.join("; "))
    }

    /// Closes `owned` newest first; a slip leaves one open.
    fn close_all(&mut self, c: &mut Code, owned: &[String]) {
        let skip = self.slip().then(|| self.below(owned.len().max(1)));
        for (i, fd) in owned.iter().enumerate().rev() {
            if skip != Some(i) {
                c.line(&format!("ex.close(ex.waker(), {fd});"));
            }
        }
    }

    /// `match r { Ok(..) => event(ok), Err(..) => event(err) };`, fresh binders.
    fn note(&mut self, c: &mut Code, r: &str, what: &str) {
        let (x, e) = (self.fresh("x"), self.fresh("e"));
        c.line(&format!(
            "match {r} {{ Ok({x}) => event(\"{what}\"), Err({e}) => event(\"{what} failed\") }};"
        ));
    }

    /// A client task the server spawns: it captures the executor and may capture `got`,
    /// bound before the executor's `with`, which outlives the task (decision 1848).
    fn client(&mut self, c: &mut Code, cl: &Client, port: i64) {
        let (s, d) = (self.fresh("s"), self.fresh("d"));
        c.open("ex.spawn(|| -> Unit {");
        if let Some(ns) = cl.nap {
            c.line(&format!("ex.nap(ex.waker(), {ns});"));
        }
        if cl.send >= 2 && self.chance(0.5) {
            // A big- or little-endian word in the message (decision 3899).
            c.line(&format!(
                "let {s}: Array[{}] u8 = array_repeat(0u8, {});",
                cl.send, cl.send
            ));
            let k = 1 + self.below(250);
            let st = if cl.send == 4 && self.chance(0.5) {
                format!(
                    "store_le<u32>(array_view_mut(&mut {s}), 0, {}u32);",
                    k * 65793 + 16777216
                )
            } else {
                format!("store_be(array_view_mut(&mut {s}), 0, {}u16);", k * 257 + 1)
            };
            c.line(&st);
        } else {
            c.line(&format!("let {s} = array_repeat(0u8, {});", cl.send));
        }
        if self.chance(0.3) {
            c.line(&format!("let o = {}(&got, 1, SeqCst);", self.got_op));
        }
        // A slip reuses one waker for the connect and the send: the second submit names a used
        // key, a halt.
        let reuse = self.slip();
        let wk = if reuse {
            c.line("let wk = ex.waker();");
            "wk"
        } else {
            "ex.waker()"
        };
        c.open(&format!("match ex.connect({wk}, {}) {{", record(port)));
        c.open(&format!("Ok({d}) => {{"));
        let owned = vec![d.clone()];
        let w = self.fresh("w");
        let g = self.guard(&owned);
        c.line(&format!(
            "let {w} = ex.send({wk}, &{d}, array_view(&{s})){g};"
        ));
        self.note(c, &w, "sent");
        if let Some(m) = cl.recv {
            let (t, v) = (self.fresh("t"), self.fresh("v"));
            c.line(&format!("let {t} = array_repeat(0u8, {m});"));
            let g = self.guard(&owned);
            c.line(&format!(
                "let {v} = ex.recv(ex.waker(), &{d}, array_view_mut(&mut {t})){g};"
            ));
            self.note(c, &v, "reply");
        }
        self.close_all(c, &owned);
        c.line("()");
        c.close("},");
        let e = self.fresh("e");
        c.line(&format!("Err({e}) => event(\"connect failed\")"));
        c.close("}");
        c.close("});");
    }

    /// The server's `accept` of connection `i` and what follows it, owning the listener `l`
    /// (and nothing else: each connection is closed before the next accept).
    fn accepts(
        &mut self,
        c: &mut Code,
        eff: &str,
        conns: &[Conn],
        i: usize,
        stop: bool,
        body_buf: bool,
    ) {
        let Some(conn) = conns.get(i) else {
            self.close_all(c, &["l".to_string()]);
            return;
        };
        let (r, cn) = (self.fresh("r"), self.fresh("c"));
        let w = if stop && i == 0 { "wr" } else { "ex.waker()" };
        let owned = vec!["l".to_string()];
        let g = self.guard(&owned);
        c.line(&format!("let {r} = ex.accept({w}, &l){g};"));
        c.open(&format!("match {r} {{"));
        c.open(&format!("Ok({cn}) => {{"));
        match conn.serve {
            Serve::Inline | Serve::Pump(_) => {
                let owned = vec!["l".to_string(), cn.clone()];
                let buf = (body_buf && i == 0).then_some("shb");
                self.serve_inline(c, eff, conn, &cn, &owned, buf);
            }
            Serve::Call => {
                let h = self.serve_helper(eff, conn);
                let g = self.guard(&owned);
                c.line(&format!("{h}[ex](ex.waker(), {cn}){g};"));
            }
            Serve::Handoff => {
                let h = self.serve_helper(eff, conn);
                c.line(&format!(
                    "ex.spawn(move({cn} on_abort {{ ex.close(ex.waker(), {cn}); () }}) || -> Unit {{ {h}[ex](ex.waker(), {cn}) }});"
                ));
            }
        }
        self.accepts(c, eff, conns, i + 1, stop, body_buf);
        c.line("()");
        c.close("},");
        let e = self.fresh("e");
        c.open(&format!("Err({e}) => {{"));
        self.close_all(c, &owned);
        c.line("event(\"accept failed\")");
        c.close("}");
        c.close("};");
    }

    /// A connection served in the server task, which closes it; counts go into `got`.
    fn serve_inline(
        &mut self,
        c: &mut Code,
        eff: &str,
        conn: &Conn,
        cn: &str,
        owned: &[String],
        buf: Option<&str>,
    ) {
        let q = self.fresh("q");
        let b = match buf {
            Some(b) => b.to_string(),
            None => {
                let b = self.fresh("b");
                c.line(&format!(
                    "let {b}: Array[{}] u8 = array_repeat(0u8, {});",
                    conn.size, conn.size
                ));
                b
            }
        };
        let g = self.guard(owned);
        let o = self.fresh("o");
        if let Serve::Pump(depth) = conn.serve {
            let f = self.pump(eff);
            c.line(&format!(
                "let {q} = {f}[ex, al](&{cn}, array_view_mut(&mut {b}), {depth}){g};"
            ));
            c.line(&format!("let {o} = {}(&got, {q}, SeqCst);", self.got_op));
        } else {
            c.line(&format!(
                "let {q} = ex.recv(ex.waker(), &{cn}, array_view_mut(&mut {b})){g};"
            ));
            c.line(&format!(
                "let {o} = {}(&got, code({q}), SeqCst);",
                self.got_op
            ));
            if buf.is_none() && conn.size >= 2 && self.chance(0.5) {
                // What arrived, read as a word (decision 3899).
                let (o2, ord) = (self.fresh("o"), self.pick(&["be", "le"]));
                c.line(&format!(
                    "let {o2} = {}(&got, wrap<u16, Int>(load_{ord}<u16>(array_view(&{b}), 0)), SeqCst);",
                    self.got_op
                ));
            }
        }
        if conn.again {
            let q2 = self.fresh("q");
            let g = self.guard(owned);
            c.line(&format!(
                "let {q2} = ex.recv(ex.waker(), &{cn}, array_view_mut(&mut {b})){g};"
            ));
            let o = self.fresh("o");
            c.line(&format!(
                "let {o} = {}(&got, code({q2}) *% 10, SeqCst);",
                self.got_op
            ));
        }
        if conn.reply {
            let y = self.fresh("y");
            let g = self.guard(owned);
            c.line(&format!(
                "let {y} = ex.send(ex.waker(), &{cn}, array_view(&{b})){g};"
            ));
            let o = self.fresh("o");
            c.line(&format!(
                "let {o} = {}(&got, code({y}) *% 100, SeqCst);",
                self.got_op
            ));
        }
        // A slip leaves the connection open: an `Fd` needs its close.
        if !self.slip() {
            c.line(&format!("ex.close(ex.waker(), {cn});"));
        }
    }

    /// A recursion accepting `n` connections on a borrowed listener, each served by a task of
    /// its own that the `Fd` moves into; answers its name.
    fn acceptor(&mut self, eff: &str, conn: &Conn) -> String {
        let h = self.serve_helper(eff, conn);
        let f = self.fresh("acc");
        self.items.push(format!(
            "fn {f}[ex: {eff}, a: Alloc](l: &Fd, n: Int) -> Int {{\n    if n > 0 {{\n        match ex.accept(ex.waker(), l) {{\n            Ok(c) => {{ ex.spawn(move(c on_abort {{ ex.close(ex.waker(), c); () }}) || -> Unit {{ {h}[ex](ex.waker(), c) }}); 1 +% {f}[ex, a](l, n -% 1) }},\n            Err(e) => 0\n        }}\n    }} else {{ 0 }}\n}}\n"
        ));
        f
    }

    /// The section's receiving recursion; answers its name.
    fn pump(&mut self, eff: &str) -> String {
        let f = format!("pump_{eff}");
        if !self
            .items
            .iter()
            .any(|i| i.starts_with(&format!("fn {f}[")))
        {
            self.items.push(format!(
                "fn {f}[ex: {eff}, a: Alloc](c: &Fd, b: &mut Slice u8, n: Int) -> Int {{\n    if n > 0 {{ let q = ex.recv(ex.waker(), c, b); code(q) +% {f}[ex, a](c, b, n -% 1) *% 10 }} else {{ 0 }}\n}}\n"
            ));
        }
        f
    }

    /// A helper serving a connection it takes by value; answers its name.
    fn serve_helper(&mut self, eff: &str, conn: &Conn) -> String {
        let h = self.fresh("serve");
        let mut c = Code::default();
        c.open(&format!("fn {h}[ex: {eff}](w: Waker, c: Fd) -> Unit {{"));
        c.line(&format!("let b = array_repeat(0u8, {});", conn.size));
        let owned = vec!["c".to_string()];
        let g = self.guard(&owned);
        c.line(&format!(
            "let q = ex.recv(w, &c, array_view_mut(&mut b)){g};"
        ));
        self.note(&mut c, "q", "served");
        if conn.again {
            let g = self.guard(&owned);
            c.line(&format!(
                "let q2 = ex.recv(ex.waker(), &c, array_view_mut(&mut b)){g};"
            ));
            self.note(&mut c, "q2", "rest");
        }
        if conn.reply {
            let g = self.guard(&owned);
            c.line(&format!(
                "let y = ex.send(ex.waker(), &c, array_view(&b)){g};"
            ));
            self.note(&mut c, "y", "echoed");
        }
        self.close_all(&mut c, &owned);
        c.line("()");
        c.close("}");
        self.items.push(c.s);
        h
    }

    // ------------------------------------------------------------ pool-backed frames

    /// Decision 1781's shapes: a suspending recursion whose frames come from a pool over an
    /// arena (or over a user `Alloc` over one, the root, an arena, the root's `Alloc`); answers
    /// the call. Its nursery's deferred same-thread children are retired with deferral
    /// (decision 13271).
    fn frames(&mut self) -> String {
        let k = self.fresh("");
        // 0 pool over an arena, 1 pool over `Bump` over an arena, 2 pool over the root, 3 an
        // arena, 4 the root.
        let from = self.rng.weighted(&[4, 2, 2, 1, 1]);
        let a = match from {
            0..=2 => format!("pl{k}.alloc"),
            3 => format!("ar{k}.alloc"),
            _ => "al".to_string(),
        };
        self.rng.span_start(SPAN_BLOCK);
        let part = self.recursion(&k, &a);
        self.rng.span_end();
        if from == 1 && !self.items.iter().any(|i| i.starts_with("handler Bump")) {
            self.items.push(
                "handler Bump[up: Alloc] for Alloc region up {\n    tail alloc(l: Layout) { event(\"a\"); up.alloc(l) }\n    tail free(p: Mem[_]) { up.free(p) }\n    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }\n}\n"
                    .into(),
            );
        }
        let destroy = !self.slip();
        let f = format!("frames{k}");
        let mut c = Code::default();
        c.open(&format!("fn {f}[al: Alloc]() -> Int {{"));
        let mut closers = 0;
        if matches!(from, 0 | 1 | 3) {
            c.line(&format!("let ar{k} = arena[al]();"));
            c.open(&format!("with ar{k} {{"));
            closers += 1;
        }
        if from == 1 {
            c.open(&format!("with bp{k} = Bump[ar{k}.alloc] {{"));
            closers += 1;
        }
        let pooled = from <= 2;
        if pooled {
            let up = match from {
                0 => format!("ar{k}.alloc"),
                1 => format!("bp{k}"),
                _ => "al".to_string(),
            };
            c.line(&format!("let pl{k} = pool[{up}]();"));
            c.open(&format!("let r{k} = with pl{k} {{"));
        }
        let v = format!("f{k}x0");
        for l in format!("let {v} = {};", part.s.trim_end()).lines() {
            c.line(l);
        }
        c.line(&v);
        if pooled {
            c.close("};");
            if destroy {
                c.line(&format!("destroy pl{k};"));
            }
            c.line(&format!("r{k}"));
        }
        for _ in 0..closers {
            c.close("}");
        }
        c.close("}");
        self.items.push(c.s);
        format!("{f}[al]()")
    }

    /// A suspending call cycle through `a`: answers its `with` expression.
    fn recursion(&mut self, k: &str, a: &str) -> Code {
        let once = self.chance(0.6);
        let clause = if once && self.chance(0.7) {
            "once"
        } else {
            "linear"
        };
        let mutual = self.chance(0.5);
        let after = self.chance(0.4);
        let depth = 1 + self.below(5);
        let ev = self.chance(0.5);
        let (eff, h) = (format!("Yield{k}"), format!("Sum{k}"));
        self.items.push(format!(
            "effect {eff} {{ {} op yield_(v: Int) -> Unit; tail op total() -> Int; }}\nhandler {h}(mut n: Int) for {eff} {{\n    {clause} yield_(v: Int) cont k {{ self.n = self.n +% v; {}resume k(()) }}\n    tail total() {{ self.n }}\n}}\n",
            if once { "once" } else { "linear" },
            if ev { "event(\"y\"); " } else { "" }
        ));
        let (fa, fb) = (format!("ev{k}"), format!("od{k}"));
        let next = |me: &str| {
            if mutual && me == fa {
                fb.clone()
            } else {
                fa.clone()
            }
        };
        for me in [fa.clone(), fb.clone()]
            .iter()
            .take(1 + usize::from(mutual))
        {
            let call = format!("{}[y, a](i -% 1)", next(me));
            let body = match after {
                true => format!("{call}; y.yield_(i)"),
                false => format!("y.yield_(i); {call}"),
            };
            self.items.push(format!(
                "fn {me}[y: {eff}, a: Alloc](i: Int) -> Unit {{ if i > 0 {{ {body} }} else {{ () }} }}\n"
            ));
        }
        let mut c = Code::default();
        c.line(&format!(
            "with sm{k} = {h}(0) {{ {fa}[sm{k}, {a}]({depth}); sm{k}.total() }}"
        ));
        c
    }

    // ------------------------------------------------------------ closures

    /// Decision 1780's shapes: a function handed a closure literal with a capability parameter,
    /// which it serves with its own handler, recursing with a fresh literal (or the one it was
    /// handed), alone or mutually; or a region-polymorphic `Alloc[r]` literal each activation
    /// serves with an owner of its own. Answers the call.
    fn closures(&mut self) -> String {
        let k = self.fresh("");
        match self.rng.weighted(&[2, 1, 2, 2]) {
            0 => self.cap_handoff(&k, CapEff::Panic),
            1 => self.cap_handoff(&k, CapEff::Throw),
            2 => self.cap_handoff(&k, CapEff::Tick),
            _ => self.alloc_handoff(&k),
        }
    }

    fn cap_handoff(&mut self, k: &str, e: CapEff) -> String {
        let mutual = self.chance(0.4);
        let depth = 1 + self.below(4);
        let eff = match e {
            CapEff::Panic => "Panic".to_string(),
            CapEff::Throw => "Throw".to_string(),
            CapEff::Tick => format!("Tick{k}"),
        };
        let op = match e {
            CapEff::Panic => "panic",
            CapEff::Throw => "throw",
            CapEff::Tick => "tick",
        };
        match e {
            CapEff::Panic | CapEff::Throw => {
                let h = format!("Catch{eff}");
                if !self.items.iter().any(|i| i.starts_with(&format!("handler {h}<"))) {
                    self.items.push(format!(
                        "handler {h}<T: linear> for {eff} {{ raise {op}(m: Str) {{ event(m); Err<T, Str>(m) }} }}\n"
                    ));
                }
            }
            CapEff::Tick => self.items.push(format!(
                "effect {eff} {{ tail op tick() -> Int; }}\nhandler Count{k}(mut n: Int) for {eff} {{ tail tick() {{ self.n = self.n +% 1; self.n }} }}\n"
            )),
        }
        let helper = format!("hp{k}");
        let mut helped = false;
        let fs: Vec<String> = (0..1 + usize::from(mutual))
            .map(|i| format!("{}{k}", ["fa", "fb"][i]))
            .collect();
        for (i, me) in fs.iter().enumerate() {
            self.rng.span_start(SPAN_HELPER);
            let callee = fs[(i + 1) % fs.len()].clone();
            let b = self.fresh("p");
            let v = self.fresh("v");
            let mut c = Code::default();
            c.open(&format!(
                "fn {me}(f: fn[{b}: {eff}]() -> Int, n: Int) -> Int {{"
            ));
            let h = self.fresh("h");
            match e {
                CapEff::Tick => c.line(&format!(
                    "let {v} = with {h} = Count{k}(n *% {}) {{ f[{h}]() }};",
                    i + 1
                )),
                _ => {
                    let s = self.fresh("s");
                    c.line(&format!(
                        "let {s} = with {h} = Catch{eff}<Int> {{ Ok<Int, Str>(f[{h}]()) }};"
                    ));
                    let (x, m) = (self.fresh("x"), self.fresh("m"));
                    c.line(&format!(
                        "let {v} = match {s} {{ Ok({x}) => {x}, Err({m}) => {} }};",
                        7 * (i + 1)
                    ));
                }
            }
            // The literal handed on: fresh (decision 1780), or the one this call was handed.
            let lit = if self.chance(0.2) {
                "f".to_string()
            } else {
                let (lit, uses) = self.cap_literal(e, &eff, op, &helper, true);
                helped |= uses;
                lit
            };
            c.line(&format!(
                "if n > 0 {{ {v} +% {callee}({lit}, n -% 1) }} else {{ {v} }}"
            ));
            c.close("}");
            self.items.push(c.s);
            self.rng.span_end();
        }
        let (lit, uses) = self.cap_literal(e, &eff, op, &helper, false);
        helped |= uses;
        if helped {
            let b = self.fresh("p");
            let body = match e {
                CapEff::Tick => format!("{b}.tick() +% x"),
                _ => format!("if x > 1 {{ x }} else {{ {b}.{op}(\"helper\") }}"),
            };
            self.items.push(format!(
                "fn {helper}[{b}: {eff}](x: Int) -> Int {{ {body} }}\n"
            ));
        }
        format!("{}({lit}, {depth})", fs[0])
    }

    /// A literal `fn[b: E] || -> Int { … }`; `captures` lets its body read the enclosing `n`.
    /// Answers it and whether it calls the helper.
    fn cap_literal(
        &mut self,
        e: CapEff,
        eff: &str,
        op: &str,
        helper: &str,
        captures: bool,
    ) -> (String, bool) {
        let b = self.fresh("p");
        let n = if captures { "n" } else { "3" };
        let msg = self.fresh("m");
        let perform = match e {
            CapEff::Tick => format!("{b}.tick()"),
            _ => format!("{b}.{op}(\"{msg}\")"),
        };
        let (body, helped) = match self.rng.weighted(&[3, 3, 1, 2]) {
            0 => (perform, false),
            1 => {
                let at = self.below(3);
                let other = match e {
                    CapEff::Tick => format!("{b}.tick() +% {n}"),
                    _ => n.to_string(),
                };
                (
                    format!("if {n} == {at} {{ {perform} }} else {{ {other} }}"),
                    false,
                )
            }
            2 => (n.to_string(), false),
            _ => (format!("{helper}[{b}]({n})"), true),
        };
        (format!("fn[{b}: {eff}] || -> Int {{ {body} }}"), helped)
    }

    /// A region-polymorphic literal boxing through the `Alloc[r]` each activation supplies
    /// from an arena or pool of its own, handed on to the recursive call. `Blob` is sometimes
    /// over-aligned (systems.md §19), up to past an arena's chunk alignment cap.
    fn alloc_handoff(&mut self, k: &str) -> String {
        if !self.items.iter().any(|i| i.starts_with("struct Blob")) {
            let align = if self.chance(0.4) {
                format!(" align({})", 1u64 << self.below(9))
            } else {
                String::new()
            };
            self.items
                .push(format!("struct Blob: forget{align} {{ n: Int }}\n"));
        }
        let pooled = self.chance(0.6);
        let depth = 1 + self.below(3);
        let f = format!("sv{k}");
        let ty = "for<r: region> fn[a: Alloc[r]](Int) -> Box[r] Blob";
        let lit = |g: &mut Self, what: &str| {
            let (r, a, x) = (g.fresh("r"), g.fresh("a"), g.fresh("x"));
            let scale = g.pick(&[1, 2]);
            format!(
                "for<{r}: region>[{a}: Alloc[{r}]] |{x}: Int| -> Box[{r}] Blob {{ event(\"{what}\"); new[{a}] Blob {{ n: {x} *% {scale} }} }}"
            )
        };
        let inner = if self.chance(0.2) {
            "route".to_string()
        } else {
            lit(self, "inner")
        };
        let mut c = Code::default();
        c.open(&format!(
            "fn {f}[al: Alloc[heap]](route: {ty}, depth: Int) -> Int {{"
        ));
        let o = format!("o{k}");
        let body = [
            format!("let b = route[{o}.alloc](depth);"),
            "let n = b.n;".to_string(),
            "destroy b;".to_string(),
            format!("if depth > 0 {{ n +% {f}[al]({inner}, depth -% 1) }} else {{ n }}"),
        ];
        if pooled {
            c.line(&format!("let {o} = pool[al]();"));
            c.open(&format!("let v = with {o} {{"));
            for l in &body {
                c.line(l);
            }
            c.close("};");
            if !self.slip() {
                c.line(&format!("destroy {o};"));
            }
            c.line("v");
        } else {
            c.line(&format!("let {o} = arena[al]();"));
            c.open(&format!("with {o} {{"));
            for l in &body {
                c.line(l);
            }
            c.close("}");
        }
        c.close("}");
        self.items.push(c.s);
        let outer = lit(self, "outer");
        format!("{f}[al]({outer}, {depth})")
    }

    // ------------------------------------------------------------ files

    /// A `cross` executor over the file tree (R-Path, R-Device, R-Sys): its clauses submit
    /// `op_openat` beneath a shared `&Fd` field naming the file by a shared `&Slice u8` field,
    /// `op_write_at` from a borrow parameter or a clause-local copy of one (decision 2120),
    /// `op_write_at` from the path field itself, which the device reads while the body runs
    /// (R-Device clause 3), `op_read_at` and `op_close`; a `tail` clause draws entropy with
    /// `sys_run(op_getrandom)`, another may read the wall clock with `sys_run(op_realtime)`, and
    /// `finally` may wait on its own table with `sys_run_in` before it drains as the net
    /// section's does. Tasks open, write, read back and close; the body reads the path while ops
    /// lending it are in flight. Answers the call.
    fn files(&mut self) -> String {
        let root = self.root;
        let rc = root.cap();
        let k = self.fresh("");
        let par = self.chance(0.2).then(|| 1 + usize::from(self.chance(0.3)));
        let strict = if par.is_some() || self.chance(0.3) {
            " strict"
        } else {
            ""
        };
        let th = if par.is_some() { ", th: Threads" } else { "" };
        self.threads |= par.is_some();
        // Rare: the native runtime does not run the slice-1 ops yet (systems.md §27.10 step 2).
        let wall = self.chance(0.05);
        let meta = self.chance(0.05);
        let (eff, h) = (format!("Fs{k}"), format!("Fx{k}"));
        let mut c = Code::default();
        c.open(&format!("effect {eff} {{"));
        c.line("tail op waker() -> Waker;");
        c.line("once op openat(w: Waker, flags: Int) -> Result<Fd, Int>;");
        c.line(
            "once op write_at(w: Waker, c: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;",
        );
        c.line("once op save(w: Waker, c: &Fd) -> Result<usize, Int>;");
        c.line(
            "once op read_at(w: Waker, c: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;",
        );
        c.line("linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;");
        c.line("tail op rand(b: &mut Slice u8) -> Unit;");
        if wall {
            c.line("tail op wall() -> Int;");
        }
        if meta {
            c.line("tail op stat(follow: Int, b: &mut Slice u8) -> Result<usize, Int>;");
            c.line("tail op fstat(c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;");
            c.line("tail op link(name: &Slice u8) -> Result<Unit, Int>;");
            c.line("tail op readlink(name: &Slice u8, b: &mut Slice u8) -> Result<usize, Int>;");
            c.line("tail op list(b: &mut Slice u8) -> Result<usize, Int>;");
            c.line("tail op shut(c: &Fd, how: Int) -> Result<Unit, Int>;");
            c.line("tail op size(c: &Fd, n: usize, how: Int) -> Result<Unit, Int>;");
            c.line("tail op lock(c: &Fd, how: Int) -> Result<Unit, Int>;");
            c.line("tail op name(c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;");
        }
        c.line("tail op spawn(f: held fn() -> Unit) -> Unit;");
        c.close("}");
        c.open(&format!(
            "handler {h}[{rc}: {}{th}, sy: Sys](s: Slots[Unit, once], d: &Fd, p: &Slice u8, log: &Atomic[Int]) for {eff} shared{strict} cross {{",
            root.effect()
        ));
        c.line("tail waker() { slot_new(self.s) }");
        c.line(&format!(
            "once openat(w: Waker, flags: Int) cont k {{ slot_submit[{rc}](self.s, w, k, op_openat(self.d, self.p, flags, 0o644)) }}"
        ));
        // A slip lends the device a buffer of the clause's own, which dies when the clause
        // returns with the op in flight (R-Device clause 3).
        let wr = if self.slip() {
            format!(
                "let t: Array[1] u8 = array_repeat(0u8, 1); slot_submit[{rc}](self.s, w, k, op_write_at(c, array_view(&t), off))"
            )
        } else if self.chance(0.5) {
            format!("let b2 = b; slot_submit[{rc}](self.s, w, k, op_write_at(c, b2, off))")
        } else {
            format!("slot_submit[{rc}](self.s, w, k, op_write_at(c, b, off))")
        };
        c.line(&format!(
            "once write_at(w: Waker, c: &Fd, b: &Slice u8, off: usize) cont k {{ {wr} }}"
        ));
        c.line(&format!(
            "once save(w: Waker, c: &Fd) cont k {{ slot_submit[{rc}](self.s, w, k, op_write_at(c, self.p, 0usize)) }}"
        ));
        // A slip writes the buffer it handed the device (R-Device clause 4).
        let after = if self.slip() {
            "; let z = byte_put(b, 0, 1u8); ()"
        } else {
            ""
        };
        c.line(&format!(
            "once read_at(w: Waker, c: &Fd, b: &mut Slice u8, off: usize) cont k {{ slot_submit[{rc}](self.s, w, k, op_read_at(c, b, off)){after} }}"
        ));
        c.line(&format!(
            "linear close(w: Waker, fd: Fd) cont k {{ slot_submit[{rc}](self.s, w, k, op_close(fd)) }}"
        ));
        c.line("tail rand(b: &mut Slice u8) { sys_run[sy](op_getrandom(b)) }");
        if wall {
            c.line("tail wall() { sys_run[sy](op_realtime()) }");
        }
        if meta {
            // Each reads the shared directory and path fields for the call alone (R-Sys clause 3).
            c.line("tail stat(follow: Int, b: &mut Slice u8) { sys_run[sy](op_statat(self.d, self.p, follow, b)) }");
            c.line("tail fstat(c: &Fd, b: &mut Slice u8) { sys_run[sy](op_fstat(c, b)) }");
            // The program's file under `name` too: by a link, as a second name, moved or swapped.
            let named = self.pick(&[
                "op_symlinkat(self.d, self.p, name)",
                "op_linkat(self.d, self.p, name)",
                "op_renameat(self.d, self.p, name, 1)",
                "op_renameat(self.d, self.p, name, 2)",
            ]);
            c.line(&format!(
                "tail link(name: &Slice u8) {{ sys_run[sy]({named}) }}"
            ));
            c.line("tail readlink(name: &Slice u8, b: &mut Slice u8) { sys_run[sy](op_readlinkat(self.d, name, b)) }");
            c.line("tail list(b: &mut Slice u8) { sys_run[sy](op_list(self.d, b, 0usize)) }");
            // On a directory both answer `ENOTSOCK`; A-net-shutdown-sim runs them on a connection.
            c.line("tail shut(c: &Fd, how: Int) { sys_run[sy](op_shutdown(c, how)) }");
            c.line("tail size(c: &Fd, n: usize, how: Int) { sys_run[sy](op_set_size(c, n, how)) }");
            c.line("tail lock(c: &Fd, how: Int) { sys_run[sy](op_lock(c, how)) }");
            c.line("tail name(c: &Fd, b: &mut Slice u8) { sys_run[sy](op_sockname(c, 0, b)) }");
        }
        c.line("tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }");
        let pre: Vec<String> = match self.chance(0.3) {
            true => vec![format!(
                "let tw = sys_run_in[sy](self.s, op_timeout({}));",
                self.pick(&[0, 1])
            )],
            false => Vec::new(),
        };
        self.drain(&mut c, par, &pre);
        c.close("}");
        self.items.push(c.s);
        if !self.items.iter().any(|i| i.starts_with("fn code(")) {
            self.items.push(
                "fn code(r: Result<usize, Int>) -> Int {\n    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }\n}\n"
                    .into(),
            );
        }

        let f = format!("files{k}");
        let thc = if par.is_some() { ", th" } else { "" };
        let mut c = Code::default();
        c.open(&format!(
            "fn {f}[{rc}: {}{th}, sy: Sys, al: Alloc]() -> Int {{",
            root.effect()
        ));
        c.line("let got = atomic(0);");
        c.line("let log = atomic(0);");
        c.line("let pth: Array[1] u8 = array_repeat(0u8, 1);");
        c.line(&format!(
            "let named = byte_put(array_view_mut(&mut pth), 0, {}u8);",
            97 + self.below(26)
        ));
        c.open("let r = match sys_run[sy](op_cwd()) {");
        c.open("Ok(d) => {");
        c.open(&format!(
            "with ex = {h}[{rc}{thc}, sy](slots[al](), &d, array_view(&pth), &log) {{"
        ));
        let tasks = 1 + self.below(2);
        for i in 0..tasks {
            self.rng.span_start(SPAN_STMT);
            let fd = self.fresh("f");
            let owned = vec![fd.clone()];
            let flags = if i == 0 { 15 } else { 7 };
            c.open("ex.spawn(|| -> Unit {");
            c.open(&format!("match ex.openat(ex.waker(), {flags}) {{"));
            c.open(&format!("Ok({fd}) => {{"));
            let (o, w) = (self.fresh("o"), self.fresh("w"));
            let n = self.pick(&[1, 2, 4]);
            c.line(&format!("let {o}: Array[{n}] u8 = array_repeat(0u8, {n});"));
            c.line(&format!(
                "let {} = byte_put(array_view_mut(&mut {o}), 0, {}u8);",
                self.fresh("ok"),
                1 + self.below(200)
            ));
            let off = self.pick(&[0, 1, 3]);
            let g = self.guard(&owned);
            c.line(&format!(
                "let {w} = ex.write_at(ex.waker(), &{fd}, array_view(&{o}), {off}usize){g};"
            ));
            self.note(&mut c, &w, "wrote");
            if self.chance(0.4) {
                let sv = self.fresh("sv");
                let g = self.guard(&owned);
                c.line(&format!("let {sv} = ex.save(ex.waker(), &{fd}){g};"));
                self.note(&mut c, &sv, "saved");
            }
            let (bk, q, x) = (self.fresh("bk"), self.fresh("q"), self.fresh("x"));
            let m = self.pick(&[1, 2, 4, 8]);
            c.line(&format!(
                "let {bk}: Array[{m}] u8 = array_repeat(0u8, {m});"
            ));
            let g = self.guard(&owned);
            c.line(&format!(
                "let {q} = ex.read_at(ex.waker(), &{fd}, array_view_mut(&mut {bk}), 0usize){g};"
            ));
            c.line(&format!(
                "let {x} = {}(&got, code({q}), SeqCst);",
                self.got_op
            ));
            if meta {
                // Of another length and locked, each a code; the lock goes with the descriptor.
                let (y, n) = (self.fresh("y"), self.pick(&[0, 1, 3]));
                let (reserve, how) = (self.pick(&[0, 1]), self.pick(&[0, 1, 2]));
                c.line(&format!(
                    "let {y} = {}(&got, match ex.size(&{fd}, {n}usize, {reserve}) {{ Ok(u) => 0, Err(e) => e }} +% match ex.lock(&{fd}, {how}) {{ Ok(u) => 0, Err(e) => e }}, SeqCst);",
                    self.got_op
                ));
            }
            self.close_all(&mut c, &owned);
            c.line("()");
            c.close("},");
            let e = self.fresh("e");
            c.line(&format!("Err({e}) => event(\"open failed\")"));
            c.close("}");
            c.close("});");
            self.rng.span_end();
        }
        if self.chance(0.5) {
            let (rb, y) = (self.fresh("rb"), self.fresh("y"));
            c.line(&format!("let {rb}: Array[2] u8 = array_repeat(0u8, 2);"));
            c.line(&format!("ex.rand(array_view_mut(&mut {rb}));"));
            c.line(&format!(
                "let {y} = {}(&got, match byte_get(array_view(&{rb}), 1) {{ Some(v) => from<u8, Int>(v), None => 0 }}, SeqCst);",
                self.got_op
            ));
        }
        if wall {
            // The simulated wall clock stands still between two reads with no timeout between.
            let y = self.fresh("y");
            c.line(&format!(
                "let {y} = {}(&got, ex.wall() -% ex.wall(), SeqCst);",
                self.got_op
            ));
        }
        if meta {
            // A link to the path, its target read back, both records and a listing with kinds,
            // each answer summed: the device's answers are the program's (a code or a count).
            let (rb, nm, lb, y) = (
                self.fresh("rb"),
                self.fresh("nm"),
                self.fresh("lb"),
                self.fresh("y"),
            );
            c.line(&format!(
                "let {rb}: Array[128] u8 = array_repeat(0u8, 128);"
            ));
            c.line(&format!("let {nm}: Array[1] u8 = array_repeat(0u8, 1);"));
            c.line(&format!(
                "let {} = byte_put(array_view_mut(&mut {nm}), 0, 108u8);",
                self.fresh("ok")
            ));
            c.line(&format!("let {lb}: Array[8] u8 = array_repeat(0u8, 8);"));
            let follow = self.pick(&[0, 1]);
            c.line(&format!(
                "let {y} = {}(&got, code(ex.stat({follow}, array_view_mut(&mut {rb}))) +% code(ex.fstat(&d, array_view_mut(&mut {rb}))) +% match ex.link(array_view(&{nm})) {{ Ok(u) => 0, Err(e) => e }} +% code(ex.readlink(array_view(&{nm}), array_view_mut(&mut {lb}))) +% code(ex.list(array_view_mut(&mut {rb}))) +% match ex.shut(&d, {follow}) {{ Ok(u) => 0, Err(e) => e }} +% code(ex.name(&d, array_view_mut(&mut {lb}))), SeqCst);",
                self.got_op
            ));
        }
        // The body reads the path the device may be reading; a slip writes it, which the
        // `with`'s loan and the instance running beside its body forbid (R-Loan, R-Spawn
        // clause 21).
        if self.slip() {
            c.line("let ok2 = byte_put(array_view_mut(&mut pth), 0, 98u8);");
        } else {
            let pk = self.fresh("pk");
            c.line(&format!(
                "let {pk} = {}(&got, match byte_get(array_view(&pth), 0) {{ Some(v) => from<u8, Int>(v), None => 0 }}, SeqCst);",
                self.got_op
            ));
        }
        c.line("()");
        c.close("};");
        c.line("sys_run[sy](op_close(d));");
        c.line("0");
        c.close("},");
        c.line("Err(e) => e");
        c.close("};");
        c.line("r +% atomic_load(&got, SeqCst) +% atomic_load(&log, SeqCst) *% 1000");
        c.close("}");
        self.items.push(c.s);
        format!("{f}[{rc}{thc}, sy, al]()")
    }
}

/// The effect of a handed-on literal's capability parameter.
#[derive(Clone, Copy)]
enum CapEff {
    Panic,
    Throw,
    /// A user `tail` effect with a counting handler.
    Tick,
}

/// The address record (systems.md §27.2) of `127.0.0.1:port` as a Core W byte string.
fn record(port: i64) -> String {
    let [lo, hi] = (port as u16).to_le_bytes();
    format!("b\"\\x04\\x00\\x{lo:02x}\\x{hi:02x}\\x7f\\x00\\x00\\x01\"")
}
