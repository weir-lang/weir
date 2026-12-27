// corpus.md §5.R.6 A-par-yield-gives-way ✅ R-Par, §4 device turn: branch 0's executor always finds its yielding task ready, so it never waits; once a row of hand-outs had a device turn, its `slot_next` hands over to branch 1, which sets the flag the task yields for
// On the default path branch 1 has not started when the row begins. Before the rule that path, and every one with no preemption, ran out of fuel.
//~ OUTCOME value 1
//~ EVERY value 1
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op yield_now() -> Unit;
}
handler One(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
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
handler Pair[th: Threads, al: Alloc](woke: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                with ex = One(slots[al]()) {
                    ex.spawn(|| -> Unit { loop { if atomic_load(self.woke, SeqCst) == 0 { ex.yield_now() } else { break } } })
                }
            } else {
                atomic_store(self.woke, 1, SeqCst)
            }
        }
    }
}

// --- case ---
fn main[th: Threads, al: Alloc]() -> Int {
    let woke = atomic(0);
    with p = Pair[th, al](&woke) { p.nop() };
    atomic_load(&woke, SeqCst)
}
