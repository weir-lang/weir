// corpus.md §5.R.6 A-io-loopback-reap-at ✅ On the root's `Loopback` the program picks which enabled entry completes: `slot_reap_at[lb](self.s, slot_enabled[lb](self.s) -% 1)` completes the newest of four in-flight timeouts each time, one outcome where the device's choice gives eighteen (A-io-completion-order); an index at the count answers 0 and readies nothing

// --- shared setup ---
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Timers[lb: Loopback](s: Slots[Unit, once], misses: &Atomic[Int]) for Dev shared strict cross {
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
                let n = slot_enabled[lb](self.s);
                let miss = slot_reap_at[lb](self.s, n);
                let m = fetch_add(self.misses, miss, SeqCst);
                let hit = slot_reap_at[lb](self.s, n -% 1);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
// Each task records its id at completion position p with weight 10^p: the newest first reads 1234; `misses` stays 0.
//~ OUTCOMES value 1234
fn main[lb: Loopback, al: Alloc]() -> Int {
    let cnt = atomic(0);
    let out = atomic(0);
    let misses = atomic(0);
    with ex = Timers[lb](slots[al](), &misses) {
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 1);
            let p = fetch_add(&cnt, 1, SeqCst);
            let m = if p == 0 { 1 } else if p == 1 { 10 } else if p == 2 { 100 } else { 1000 };
            let o = fetch_add(&out, m, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 1);
            let p = fetch_add(&cnt, 1, SeqCst);
            let m = if p == 0 { 1 } else if p == 1 { 10 } else if p == 2 { 100 } else { 1000 };
            let o = fetch_add(&out, m +% m, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 1);
            let p = fetch_add(&cnt, 1, SeqCst);
            let m = if p == 0 { 1 } else if p == 1 { 10 } else if p == 2 { 100 } else { 1000 };
            let o = fetch_add(&out, m +% m +% m, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 1);
            let p = fetch_add(&cnt, 1, SeqCst);
            let m = if p == 0 { 1 } else if p == 1 { 10 } else if p == 2 { 100 } else { 1000 };
            let o = fetch_add(&out, m +% m +% m +% m, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&out, SeqCst) +% atomic_load(&misses, SeqCst) *% 100000
}
