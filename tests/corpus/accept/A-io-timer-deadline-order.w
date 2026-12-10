// corpus.md §5.R.6 A-io-timer-deadline-order ✅ R-Device clause 10, §4 device clock: two timeouts in flight together complete earliest deadline first, the one-microsecond one submitted after the one-second one before it, and the clock ends at the later deadline, one second, not the sum of the two delays
// One worker submits both before it reaps, so the default path completes the 1000 ns timer first (rank 0: 10, reading 1000: 100) and the 10^9 ns one second (rank 1: 2, reading 10^9: 200), the clock ending at 10^9 (times 1000). `explore`'s reordering completes the one-second timer first (1, 200) and the other then reads the same 10^9 (rank 1: 20, 500), since the clock never goes back.
//~ OUTCOME value 1000000000312
//~ OUTCOMES value 1000000000312 | value 1000000000721
// --- shared setup ---
effect Tasks {
    once op sleep(d: Int) -> Unit;
    tail op now() -> Int;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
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
    let got = atomic(0);
    let rank = atomic(0);
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            ex.sleep(1000000000);
            let r = fetch_add(&rank, 1, SeqCst);
            let o = fetch_add(&got, r +% 1, SeqCst);
            let t = fetch_add(&got, if ex.now() == 1000000000 { 200 } else { 400 }, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.sleep(1000);
            let r = fetch_add(&rank, 1, SeqCst);
            let o = fetch_add(&got, (r +% 1) *% 10, SeqCst);
            let t = fetch_add(&got, if ex.now() == 1000 { 100 } else { 500 }, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 1000
}
