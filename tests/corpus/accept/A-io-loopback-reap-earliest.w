// corpus.md §5.R.6 A-io-loopback-reap-earliest ✅ `slot_reap[lb]` on the root's `Loopback` makes no `device` choice: the first in the device's order completes, so four in-flight timeouts of 40, 30, 20 and 10 ns, submitted in that order, complete earliest deadline first on every path, one outcome where `slot_reap[rx]` explores several (A-io-completion-order)

// --- shared setup ---
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Timers[lb: Loopback](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[lb](self.s, w, k, op_timeout(ns)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[lb](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
// Each task records its id at completion position p with weight 10^p: deadline order reads 1234.
//~ OUTCOMES value 1234
fn main[lb: Loopback, al: Alloc]() -> Int {
    let cnt = atomic(0);
    let out = atomic(0);
    with ex = Timers[lb](slots[al]()) {
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 40);
            let p = fetch_add(&cnt, 1, SeqCst);
            let m = if p == 0 { 1 } else if p == 1 { 10 } else if p == 2 { 100 } else { 1000 };
            let o = fetch_add(&out, m, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 30);
            let p = fetch_add(&cnt, 1, SeqCst);
            let m = if p == 0 { 1 } else if p == 1 { 10 } else if p == 2 { 100 } else { 1000 };
            let o = fetch_add(&out, m +% m, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 20);
            let p = fetch_add(&cnt, 1, SeqCst);
            let m = if p == 0 { 1 } else if p == 1 { 10 } else if p == 2 { 100 } else { 1000 };
            let o = fetch_add(&out, m +% m +% m, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 10);
            let p = fetch_add(&cnt, 1, SeqCst);
            let m = if p == 0 { 1 } else if p == 1 { 10 } else if p == 2 { 100 } else { 1000 };
            let o = fetch_add(&out, m +% m +% m +% m, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
