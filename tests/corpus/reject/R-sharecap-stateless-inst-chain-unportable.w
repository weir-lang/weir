// corpus.md §5.L.6 R-sharecap-stateless-inst-chain-unportable ❌ R-Spawn, R-Migrate: a stateless handler reached through a `shared` instance's Δ_inst performs on an exclusive handler with state, so neither token is portable (decision 6125)
// As R-exec-conn-pool-excl-logger with `Trace` stateless over `Count`, an exclusive handler with state: `Trace` has no fields, but a token of its Δ_inst is not portable, so its own is not (R-ShareCap clause 1), nor is `ConnPool`'s, whose Δ_inst holds it. Unchecked, a task on a worker thread logs through `Count`, created on thread 0 (migration monitor).
//~ ERROR R-Migrate @63
//~ ERROR R-Spawn @63
//~ ERROR R-Migrate @64
//~ ERROR R-Spawn @64
//~ UNCHECKED violation migration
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
effect Log { tail op log(m: Str) -> Unit; }
handler Count(base: Int) for Log { tail log(m: Str) { let k = self.base +% 1; event("count") } }
handler Trace[cn: Log] for Log { tail log(m: Str) { cn.log(m); event(m) } }
effect Conns { tail op get() -> Int; tail op put(c: Int) -> Unit; }
handler ConnPool[lg: Log, a: Alloc](next: Atomic[Int], open: Atomic[Int]) for Conns shared {
    tail get() { alloc_raw<Int>[a](1usize); let o = fetch_add(&self.open, 1, SeqCst); lg.log("get"); fetch_add(&self.next, 1, SeqCst) }
    tail put(c: Int) { let o = fetch_add(&self.open, 0 -% 1, SeqCst); lg.log("put") }
}
fn main[rx: Reactor, th: Threads, a: Alloc]() -> Int {
    let used = atomic(0);
    with cn = Count(0) {
        with lg = Trace[cn] {
            with db = ConnPool[lg, a](atomic(1), atomic(0)) {
                with ex = Pool[rx, th](slots[a]()) {
                    ex.spawn(|| -> Unit { let c = db.get(); ex.readable(1); let o = fetch_add(&used, c, SeqCst); db.put(c) });
                    ex.spawn(|| -> Unit { let c = db.get(); ex.readable(2); let o = fetch_add(&used, c, SeqCst); db.put(c) });
                    ()
                }
            }
        }
    };
    atomic_load(&used, SeqCst)
}
