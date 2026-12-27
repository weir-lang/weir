// corpus.md §5.R.6 A-io-yield-beside-timer ✅ R-Device clause 10, §4 device turn: a task that yields until another's sleep ends is always ready, so its executor never reaps; the device has a turn after each 61 hand-outs of a row, its clock a millisecond on, and completes the timer once the clock is at its deadline
// The 2 ms sleep ends at the row's second turn. The value is the clock at the end plus the flag the sleeper set. Before the rule every path ran out of fuel.
//~ OUTCOME value 2000001
//~ EVERY value 2000001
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
    let woke = atomic(0);
    with ex = One[rx](slots[al]()) {
        ex.spawn(|| -> Unit { ex.nap(2000000); atomic_store(&woke, 1, SeqCst) });
        ex.spawn(|| -> Unit { loop { if atomic_load(&woke, SeqCst) == 0 { ex.yield_now() } else { break } } })
    };
    sys_run[sy](op_now()) +% atomic_load(&woke, SeqCst)
}
