// corpus.md §5.R.6 A-io-spawned-row-takes-no-time ✅ §4 device turn: 122 tasks made in a row, each of which runs once and ends, give the device no turn, so its clock stays at 0
// A task made is no task that put itself back, which A-io-yield-beside-timer counts. The value is the clock at the end plus the tasks that ran; counted, the row would hold a turn, 61 µs.
//~ OUTCOME value 122
//~ EVERY value 122
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op yield_now() -> Unit;
    once op nap(d: Int) -> Unit;
}
handler One[rx: Reactor](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    once nap(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    finally {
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
        };
        slot_drop(self.s)
    }
}

// --- case ---
fn main[rx: Reactor, sy: Sys, al: Alloc]() -> Int {
    let ran = atomic(0);
    with ex = One[rx](slots[al]()) {
        for i in 0..122 { ex.spawn(|| -> Unit { atomic_store(&ran, atomic_load(&ran, SeqCst) +% 1, SeqCst) }) }
    };
    sys_run[sy](op_now()) +% atomic_load(&ran, SeqCst)
}
