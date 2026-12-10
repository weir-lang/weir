// corpus.md §5.R.6 A-io-timers-before-sleeper-tie ✅ R-Device clause 10, §4 device clock: with every thread blocked beside a sleeper, the device completes timers of equal deadline due before it oldest first: two 30 ns timers complete in submission order, both before a 100 ns sleeper wakes
// Two workers: task A sleeps 100 ns under `sys_run`, so the other worker waits in `slot_next` while B's and C's 30 ns timers are in flight; each task records an event as it resumes.
//~ OUTCOME value 0
//~ TRACE B, C, A
// --- shared setup ---
effect Tasks {
    once op sleep(d: Int) -> Unit;
    tail op nap(d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    tail nap(d: Int) { sys_run[sy](op_timeout(d)) }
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
        slot_drop(self.s)
    }
}
// --- case ---
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit { ex.nap(100); event("A") });
        ex.spawn(|| -> Unit { ex.sleep(30); event("B") });
        ex.spawn(|| -> Unit { ex.sleep(30); event("C") });
        ()
    };
    0
}
