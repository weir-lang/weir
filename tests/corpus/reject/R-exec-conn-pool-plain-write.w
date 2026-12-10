// corpus.md §5.R.5 R-exec-conn-pool-plain-write ❌ R-Spawn, R-Migrate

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
// As A-exec-conn-pool with `next: Int` and `self.next = id + 1`: the token is affine, so the `held` tasks may not capture it, nor hold it across a `strict` suspension. Unchecked, the two workers' `get`s race on `self.next` (data-race monitor). As A-exec-conn-pool with `next: Int` written plainly: the pool's token is affine (R-SharedState), so the tasks may neither capture it nor hold it across `ex.readable`.
//~ ERROR R-Migrate @68
//~ ERROR R-Spawn @68
//~ ERROR R-Migrate @69
//~ ERROR R-Spawn @69
//~ UNCHECKED violation data-race
effect Log { tail op log(m: Str) -> Unit; }
handler Trace for Log shared { tail log(m: Str) { event(m) } }
effect Conns { tail op get() -> Int; tail op put(c: Int) -> Unit; }
handler ConnPool[lg: Log, a: Alloc](mut next: Int, open: Atomic[Int]) for Conns shared {
    tail get() { alloc_raw<Int>[a](1usize); let o = fetch_add(&self.open, 1, SeqCst); lg.log("get"); let id = self.next; self.next = id +% 1; id }
    tail put(c: Int) { let o = fetch_add(&self.open, 0 -% 1, SeqCst); lg.log("put") }
}
fn main[rx: Reactor, th: Threads, a: Alloc]() -> Int {
    let used = atomic(0);
    with lg = Trace {
        with db = ConnPool[lg, a](1, atomic(0)) {
            with ex = Pool[rx, th](slots[a]()) {
                ex.spawn(|| -> Unit { let c = db.get(); ex.readable(1); let o = fetch_add(&used, c, SeqCst); db.put(c) });
                ex.spawn(|| -> Unit { let c = db.get(); ex.readable(2); let o = fetch_add(&used, c, SeqCst); db.put(c) });
                ()
            }
        }
    };
    atomic_load(&used, SeqCst)
}
