// corpus.md §5.R.5 A-exec-conn-pool-helper ✅ As A-exec-conn-pool with each task calling `fn serve[db: Conns portable, ex: Exec](src: Int, used: &Atomic[Int])`, which holds `db` across `ex.readable(src)`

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
// the declared `portable` makes `db` a portable token inside `serve`, and `ConnPool` satisfies it. Value 3 on all 972 explored paths (both waits 1 ns, as A-exec-conn-pool's); trace `get, get, put, put`.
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
fn serve[db: Conns portable, ex: Exec](src: Int, used: &Atomic[Int]) -> Unit {
    let c = db.get();
    ex.readable(src);
    let o = fetch_add(used, c, SeqCst);
    db.put(c)
}
fn main[rx: Reactor, th: Threads, a: Alloc]() -> Int {
    let used = atomic(0);
    with lg = Trace {
        with db = ConnPool[lg, a](atomic(1), atomic(0)) {
            with ex = Pool[rx, th](slots[a]()) {
                ex.spawn(|| -> Unit { serve[db, ex](1, &used) });
                ex.spawn(|| -> Unit { serve[db, ex](1, &used) });
                ()
            }
        }
    };
    atomic_load(&used, SeqCst)
}
