// corpus.md §5.R.6 A-io-sleeper-deadline-fixed ✅ R-Sys clause 2, §4 device clock: a sleeper's deadline is fixed when its `sys_run` is first evaluated, so a timer another thread completes while it sleeps, moving the clock, does not push it back: it wakes at its own deadline
// Branch 0 sleeps 1000 ns from clock 0 and waits while branch 1 can run; branch 1 naps 500 ns on a table timer, which falls due first and moves the clock to 500; branch 0 then wakes at its deadline 1000, not at 1500. A preemption that runs branch 1 first, or a `device` choice that fires the sleep early, starts one wait at the other's deadline, ending at 1500.
//~ OUTCOME value 1000
//~ OUTCOMES value 1000 | value 1500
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
handler Pair[rx: Reactor, sy: Sys, th: Threads, al: Alloc](s: Slots[Unit, once]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                sys_run[sy](op_timeout(1000))
            } else {
                with t = Timer[rx](slots[al]()) { t.nap(500) }
            }
        };
        slot_drop(self.s)
    }
}

// --- case ---
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    with p = Pair[rx, sy, th, al](slots[al]()) { p.nop() };
    sys_run[sy](op_now())
}
