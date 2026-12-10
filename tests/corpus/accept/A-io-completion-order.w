// corpus.md §5.R.6 A-io-completion-order ✅ Four in-flight timeouts complete out of submission order at most `reorder` (2) times per path, so the completion-order digits reach a bounded subset of the 24 permutations

// --- shared setup ---
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Timers[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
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
// Each task records its id at completion position p with weight 10^p, so the value reads the completion order with the first completion in the units place.
//~ OUTCOMES value 2134 | value 2143 | value 2314 | value 2341 | value 2413 | value 2431 | value 3124 | value 3142 | value 3214 | value 3241 | value 3412 | value 3421 | value 4123 | value 4132 | value 4213 | value 4231 | value 4312 | value 4321
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let cnt = atomic(0);
    let out = atomic(0);
    with ex = Timers[rx, th](slots[al]()) {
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
    atomic_load(&out, SeqCst)
}
