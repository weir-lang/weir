// corpus.md §5.L.7 R-spawn-pending-start-dead-path ❌ R-Escape, R-Bound
// As R-spawn-child-destroyed, with the `with`'s end unreachable: the task may run beside the body after `destroy b`, and the path then aborts, so the end of the executor's body, where the dependency is checked otherwise, is never reached: R-Escape where the path leaves (the throw, decision 306), where the executor's body would end, and at the `with`. An abort past an `Exec` body is R-Bound.
//~ ERROR R-Escape @39
//~ ERROR R-Escape @40
//~ ERROR R-Escape @35
//~ ERROR R-Bound @35
//~ UNCHECKED violation object-liveness
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
struct P: forget { x: Int }
fn main[th: Threads, al: Alloc, fr: Free, t: Throw]() -> Int {
    let b = new[al] P { x: 1 };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let y = b.x; () });
        destroy b;
        n.yield_now();
        t.throw("x")
    };
    0
}
