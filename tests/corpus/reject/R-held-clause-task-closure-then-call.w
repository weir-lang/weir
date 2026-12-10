// corpus.md §5.L R-held-clause-task-closure-then-call ❌ R-Envelope, R-Escape, R-Held: a `cross` executor's `spawn` clause calls its `held` argument after handing over a closure that calls it
// `task` takes only the `held` parameter itself, no closure literal, and the parameter is used only there (R-Held clause 1; R-Spawn clause 3 for `elsewhere` before, decision 6412). Also a call of `f` in the clause takes its edges there (R-Envelope); a use of `f` after `task(f)` depends on the perform site's frame, gone once the task is handed to another worker (R-Escape). A task hands the child over, so the clause runs on one worker while the other may run the task it pushed. Unchecked, the closure reads the perform site's frame after the clause handed it over (cont-capture monitor), before the two runs race.
//~ ERROR R-Envelope @9
//~ ERROR R-Escape @9
//~ ERROR R-Held @9
//~ UNCHECKED violation cont-capture
effect Sp { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler H[th: Threads](s: Slots[Unit, once]) for Sp shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(|| -> Unit { f() })); f() }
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
struct B: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let p = &mut b;
    with m = H[th](slots[al]()) {
        m.spawn(|| -> Unit { m.spawn(|| -> Unit { p.v = p.v +% 1 }) })
    };
    b.v
}
