// corpus.md §5.R.5 A-exec-conn-pool ✅ `ConnPool[lg: Log, a: Alloc](next: Atomic[Int], open: Atomic[Int])`, a `shared` handler for `Conns { get, put }`, is installed once in `main` around `Pool`; two tasks each `get` a connection, hold it across `ex.readable`, and `put` it back

// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
// Its Δ_inst (a `shared` logger, the root `Alloc`) and state are portable and its clauses write only through `fetch_add`, so its token is portable (R-ShareCap, R-SharedState): R-Spawn, R-Migrate and R-Loan pass. Value 3 on all 972 explored paths (both waits 1 ns, so the device's order choice of decision 11798, a second order per path, does not double them past the corpus's bound); trace `get, get, put, put`. A long-lived `ConnPool` owns its logger and allocator in its Δ_inst; installed once around the executor, its token is portable, so tasks on both workers use it across suspensions.
//~ OUTCOME value 3
//~ TRACE get, get, put, put
//~ EVERY value 3
effect Log { tail op log(m: Str) -> Unit; }
handler Trace for Log shared { tail log(m: Str) { event(m) } }
effect Conns { tail op get() -> Int; tail op put(c: Int) -> Unit; }
handler ConnPool[lg: Log, a: Alloc](next: Atomic[Int], open: Atomic[Int]) for Conns shared {
    tail get() { alloc_raw<Int>[a](1usize); let o = fetch_add(&self.open, 1, SeqCst); lg.log("get"); fetch_add(&self.next, 1, SeqCst) }
    tail put(c: Int) { let o = fetch_add(&self.open, 0 -% 1, SeqCst); lg.log("put") }
}
fn main[rx: Reactor, th: Threads, a: Alloc]() -> Int {
    let used = atomic(0);
    with lg = Trace {
        with db = ConnPool[lg, a](atomic(1), atomic(0)) {
            with ex = Pool[rx, th](slots[a]()) {
                ex.spawn(|| -> Unit { let c = db.get(); ex.readable(1); let o = fetch_add(&used, c, SeqCst); db.put(c) });
                ex.spawn(|| -> Unit { let c = db.get(); ex.readable(1); let o = fetch_add(&used, c, SeqCst); db.put(c) });
                ()
            }
        }
    };
    atomic_load(&used, SeqCst)
}
