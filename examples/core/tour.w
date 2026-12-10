// A tour of Weir: one mechanism (effect handlers as capabilities) does
// configuration, errors, transactions, async, cleanup and allocation.

// ── Act 1: same code, different meaning ─────────────────────────────────
// `ask` is declared `fallible`: a handler may resume or abort. Each handler
// below picks a policy; `port` never changes.
effect Config { fallible op ask(key: Str) -> Int; }
handler Defaults for Config { tail ask(key: Str) { event("config: default for port"); 8080 } }
handler Missing  for Config { fallible ask(key: Str) { event("config: port missing so bail out"); abort(0 -% 1) } }
fn port[c: Config]() -> Int { c.ask("port") +% 0 }

// ── Act 2: linear transactions that cannot leak ──────────────────────────
// `Tx` is linear: the checker forces every path, including aborts, to commit
// or roll back.
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("db: begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("db: commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("db: rollback"); discard tx }
fn transfer[t: Throw](amount: Int) -> Int {
    if amount > 100 { t.throw("error: insufficient funds") } else { amount }
}
handler Report for Throw { raise throw(m: Str) { event(m); 0 } }

// ── Act 3: async without a runtime ───────────────────────────────────────
// `park` suspends; the scheduler stores the continuation in a linear queue
// and resumes it when the `with` finishes. No threads, no futures, no colouring.
effect Park { once op park() -> Unit; }
handler Scheduler(mut q: Queue[Unit, once]) for Park {
    once park() cont k { event("sched: task parked; continuation stored"); push(self.q, k) }
    finally { event("sched: io ready; resuming task"); let k = pop(self.q); resume k(()); drop_empty(self.q) }
}

// ── Act 4: deep handlers run code after the rest of the block ────────────
effect Defer { once op defer(m: Str) -> Unit; }
handler Defers[al: Alloc] for Defer { once defer(m: Str) cont k { let r = resume k(()); event(m); r } }

// ── Act 5: allocation is an effect too ───────────────────────────────────
struct Node: forget { v: Int }
handler Tiny[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { if l.size > 0 { event("alloc: out of budget"); abort(0 -% 1) } else { up.alloc(l) } } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}

// ── Act 6: checked once, against a bound ─────────────────────────────────
// `reserve` holds an open transaction across `ask`, so `ask` must not abort
// there. Its body is checked once, with no caller in view: the checker infers
// the bound `ask: tail` and checks every call against it. `Defaults` resumes in
// place and may be supplied; supplying `Missing` is R-Bound at the call. A
// `pub fn` declares its bounds instead, `any` meaning no use moves the task:
// `pub fn reserve[db: Db any, c: Config { ask: tail } any]`.
fn reserve[db: Db, c: Config]() -> Int {
    let tx = begin[db]();
    let p = c.ask("port");
    commit[db](tx);
    p
}

fn main[alloc: Alloc]() -> Int {
    event("== act 1: handlers choose policy");
    let a = with c = Defaults { port[c]() };
    let b = with c = Missing { port[c]() };

    event("== act 2: linear transaction");
    // `coin()` is a choice point: `weir run` takes `false`, `weir explore` takes both.
    let amount = if coin() { 500 } else { 50 };
    let paid = with db = DbLog {
        with e = Report {
            let tx = begin[db]();
            let n = transfer[e](amount) on_abort tx;
            commit[db](tx);
            n
        }
    };

    event("== act 3: suspend and resume");
    with s = Scheduler(queue()) {
        event("task: waiting for socket");
        s.park();
        event("task: got data")
    };

    event("== act 4: defer runs in reverse");
    with d = Defers[alloc] {
        d.defer("cleanup: close file");
        d.defer("cleanup: unlock mutex");
        event("work: done")
    };

    event("== act 5: allocation policy");
    let scratch = arena[alloc]();
    let v = with scratch {
        let n = new[scratch.alloc] Node { v: 7 };
        let x = n.v;
        destroy n;
        x
    };
    let oom = with f = Tiny[alloc] { let n = new[f] Node { v: 1 }; let x = n.v; destroy n; x };

    event("== act 6: checked once, against a bound");
    let r = with db = DbLog { with c = Defaults { reserve[db, c]() } };

    a +% b +% paid +% v +% oom +% r
}

// `weir run examples/core/tour.w` prints:
//> outcome: value 16215
//> trace: == act 1: handlers choose policy, config: default for port, config: port missing so bail out, == act 2: linear transaction, db: begin, db: commit, == act 3: suspend and resume, task: waiting for socket, sched: task parked; continuation stored, sched: io ready; resuming task, task: got data, == act 4: defer runs in reverse, work: done, cleanup: unlock mutex, cleanup: close file, == act 5: allocation policy, alloc: out of budget, == act 6: checked once, against a bound, db: begin, config: default for port, db: commit
