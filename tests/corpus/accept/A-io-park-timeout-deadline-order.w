// corpus.md §5.R.6 A-io-park-timeout-deadline-order ✅ R-Device clauses 6 and 10, §4 device clock: a timed park nothing wakes is a timer like `op_timeout`, ordered by its deadline: a one-second park submitted before a one-microsecond timeout completes after it, `false`, the clock ending at one second
// One worker submits both before it reaps. The default path completes the 1000 ns timeout first (rank 0: 10) and the park second, answering `false` (rank 1: 2, `false`: 100), the clock ending at 10^9 (times 1000). `explore`'s reordering completes the park first (1, 100) and the timeout second (20).
//~ OUTCOME value 1000000000112
//~ OUTCOMES value 1000000000112 | value 1000000000121
// --- shared setup ---
effect Tasks {
    tail op waker() -> Waker;
    once op park(w: Waker, d: Int) -> Bool;
    once op sleep(d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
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
    let got = atomic(0);
    let rank = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let woken = ex.park(ex.waker(), 1000000000);
            let r = fetch_add(&rank, 1, SeqCst);
            let o = fetch_add(&got, (r +% 1) +% if woken { 300 } else { 100 }, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.sleep(1000);
            let r = fetch_add(&rank, 1, SeqCst);
            let o = fetch_add(&got, (r +% 1) *% 10, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 1000
}
