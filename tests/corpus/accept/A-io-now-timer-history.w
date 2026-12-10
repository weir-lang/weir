// corpus.md §5.R.6 A-io-now-timer-history ✅ R-Sys clause 2, R-Device clause 10: an executor reads the clock with `sys_run[sy](op_now())` in a `tail` clause while timeouts it submitted are in flight; the simulated clock is the path's timer history, the latest deadline of the timers completed so far whatever their order (§4 device clock), so it never goes back and a task that slept `d` reads at least `d` more
// 40: the clock after both naps, submitted at 0 with deadlines 3 and 40, in whatever order they completed, not their sum 43 (decision 11795); +2: each task read at least its delay more after its nap.
//~ OUTCOMES value 402

// --- shared setup ---
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    tail op now() -> Int;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Timers[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    tail now() { sys_run[sy](op_now()) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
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
        slot_drop(self.s)
    }
}
// --- case ---
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let ok = atomic(0);
    with ex = Timers[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let t0 = ex.now();
            ex.nap(ex.waker(), 3);
            let t1 = ex.now();
            if t1 -% t0 >= 3 { let o = fetch_add(&ok, 1, SeqCst); () } else { () }
        });
        ex.spawn(|| -> Unit {
            let t0 = ex.now();
            ex.nap(ex.waker(), 40);
            let t1 = ex.now();
            if t1 -% t0 >= 40 { let o = fetch_add(&ok, 1, SeqCst); () } else { () }
        });
        ()
    };
    sys_run[sy](op_now()) *% 10 +% atomic_load(&ok, SeqCst)
}
