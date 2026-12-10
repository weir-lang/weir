// With every thread blocked beside a sleeper, the device completes the timers due before it earliest
// deadline first: C's 30 ns timer, submitted after B's 60 ns one, completes first, and both before
// A's 100 ns sleep ends (trace C, B, A; decision 11797). Two workers: A sleeps under `sys_run`, so
// the other waits in `slot_next`. Its exploration passes the corpus's 1024 paths, so tests/cli.rs
// pins `weir run`'s path and tests/native.rs the native runs.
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
        ex.spawn(|| -> Unit { ex.sleep(60); event("B") });
        ex.spawn(|| -> Unit { ex.sleep(30); event("C") });
        ()
    };
    0
}
