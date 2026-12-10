// corpus.md §5.R.6 A-io-timer-waits-for-sleeper ✅ R-Device clause 10, §4 device clock: a table timer whose deadline comes after a sleeper's does not complete before the sleeper wakes, though a thread waits in `slot_reap` for it: sleepers and timers fall due in one deadline order
// Branch 0 sleeps 1000 ns under `sys_run` (digit 1), branch 1 reaps a 5000 ns table timer (digit 2); ranks are digits from the lowest, plus the clock times 100. The default path wakes the sleeper first (21), the clock ending at 5000; a preemption after the sleeper wakes lets the timer complete before its next step (12, as on a real backend whose woken thread is descheduled), and one that submits the timer first, or a `device` choice that fires the sleep early, starts one wait at the other's deadline (clock 6000).
//~ OUTCOME value 500021
//~ OUTCOMES value 500021 | value 500012 | value 600021 | value 600012
// --- shared setup ---
effect Nap {
    once op nap(d: Int) -> Unit;
}
handler Timer[rx: Reactor](s: Slots[Unit, once]) for Nap shared strict cross {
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

effect Nop {
    tail op nop() -> Unit;
}
handler Pair[rx: Reactor, sy: Sys, th: Threads, al: Alloc](s: Slots[Unit, once], rank: &Atomic[Int], got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                sys_run[sy](op_timeout(1000));
                let r = fetch_add(self.rank, 1, SeqCst);
                let o = fetch_add(self.got, if r == 0 { 1 } else { 10 }, SeqCst);
                ()
            } else {
                with t = Timer[rx](slots[al]()) { t.nap(5000) };
                let r = fetch_add(self.rank, 1, SeqCst);
                let o = fetch_add(self.got, if r == 0 { 2 } else { 20 }, SeqCst);
                ()
            }
        };
        slot_drop(self.s)
    }
}

// --- case ---
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let rank = atomic(0);
    let got = atomic(0);
    with p = Pair[rx, sy, th, al](slots[al](), &rank, &got) { p.nop() };
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 100
}
