// corpus.md §5.L.6 A-sharecap-stateless-held-cross-spawn ✅ R-ShareCap: tasks handed as `held` arguments to a `cross` handler's op capture the token of a handler with no fields and perform on it across a migration, on the pool's worker threads (decision 6125)
// `Trace` declares no fields, so its exclusive token is portable (R-ShareCap clause 1): each closure handed to `ex.spawn` (a `held` parameter of the `shared strict cross` `Pool`, R-Held) captures `lg` and logs before and after `ex.readable`, a migrating S edge (R-Spawn, R-Migrate). Unchecked, the migration monitor finds no exclusive instance with state used off its thread.
//~ OUTCOME value 3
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
handler Trace for Log { tail log(m: Str) { event(m) } }
fn main[rx: Reactor, th: Threads, a: Alloc]() -> Int {
    let used = atomic(0);
    with lg = Trace {
        with ex = Pool[rx, th](slots[a]()) {
            ex.spawn(|| -> Unit { lg.log("a"); ex.readable(1); let o = fetch_add(&used, 1, SeqCst); lg.log("b") });
            ex.spawn(|| -> Unit { lg.log("c"); ex.readable(2); let o = fetch_add(&used, 2, SeqCst); lg.log("d") });
            ()
        }
    };
    atomic_load(&used, SeqCst)
}
