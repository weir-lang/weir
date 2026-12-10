// corpus.md §5.K.193 R-spawn-fn-value-mut-child-read ❌ W-FnValue, R-Held, R-Spawn: a fn value chosen by an `if` (each arm writing `b` through `r`) handed over as a task while the body reads `b`: a `held` argument is a closure literal, so the hand-over is R-Held, and R-Spawn for its unknown captures, and the closure-less task writes nothing more, so the read adds no line; unchecked, a data race
// Decision 1921 (decision 1822's `child_writes`): a fn-typed task with no closure summary is reported where it is handed over and writes nothing beside the body (R-Spawn there, and R-Held clause 4 now).
//~ ERROR W-FnValue @38
//~ ERROR R-Held @39
//~ ERROR R-Spawn @39
//~ ERROR W-FnValue @39
//~ UNCHECKED violation data-race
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
struct B: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 5 };
    let c = B { v: 0 };
    let r = &mut b;
    with n = Exec[th](slots[al]()) {
        let f = if c.v == 0 { || -> Unit { r.v = 9 } } else { || -> Unit { r.v = 8 } };
        n.spawn(f);
        n.yield_now();
        c.v = b.v
    };
    c.v
}
