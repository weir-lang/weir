// corpus.md §5.R.6 A-io-sleep-alone-fires-timer ✅ R-Sys clause 2, R-Device clause 10, §4 device clock: off a `par`, a `sys_run` sleep with an earlier table timer in flight completes that timer first with no reap, as io_uring and epoll do, so the executor reaps nothing
// One worker: task A submits a 50 ms table timer, task B sleeps 200 ms under `sys_run`; the value counts the executor's `slot_reap` calls: 0.
//~ OUTCOME value 0
// --- shared setup ---
effect Tasks {
    once op sleep(d: Int) -> Unit;
    tail op nap(d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool1[rx: Reactor, sy: Sys](s: Slots[Unit, once], reaps: &Atomic[Int]) for Tasks shared strict cross {
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    tail nap(d: Int) { sys_run[sy](op_timeout(d)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[rx](self.s);
                let o = fetch_add(self.reaps, 1, SeqCst);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
fn main[rx: Reactor, sy: Sys, al: Alloc]() -> Int {
    let reaps = atomic(0);
    let seen = atomic(0);
    with ex = Pool1[rx, sy](slots[al](), &reaps) {
        ex.spawn(|| -> Unit { ex.sleep(50000000); let o = fetch_add(&seen, sys_run[sy](op_now()), SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(200000000); () });
        ()
    };
    atomic_load(&reaps, SeqCst)
}
