// corpus.md §5.R.6 A-par-yield-gives-way ✅ R-Par, §4 device turn: a task of branch 0 runs an executor of its own, whose yielding task is always ready, so branch 0 never waits; once 61 yields brought a device turn, its `slot_next` hands over to branch 1, whose body begins at a `slot_next`, and which runs the task that sets the flag
// On the default path branch 1 has not begun when the row does. Before the rule that path, and every one with no preemption, ran out of fuel.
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

handler Two[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}

// --- case ---
fn main[th: Threads, al: Alloc]() -> Int {
    let woke = atomic(0);
    with two = Two[th](slots[al]()) {
        two.spawn(|| -> Unit {
            with ex = One(slots[al]()) {
                ex.spawn(|| -> Unit { loop { if atomic_load(&woke, SeqCst) == 0 { ex.yield_now() } else { break } } })
            }
        });
        two.spawn(|| -> Unit { atomic_store(&woke, 1, SeqCst) })
    };
    atomic_load(&woke, SeqCst)
}
