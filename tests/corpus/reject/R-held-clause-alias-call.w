// corpus.md §5.L R-held-clause-alias-call ❌ R-Escape, R-Held: a `cross` executor's `spawn` clause calls a `let` bound to its `held` argument after handing the argument to `task(f)`
// `let g = f` runs what `f` runs (W-FnValue clause 1), and a `held` parameter is used only as `task(f)`'s argument (R-Held clause 1; R-Spawn clause 3 for `elsewhere` before, decision 6412). Also a use of `f` after `task(f)` depends on the perform site's frame, gone once the task is handed to another worker (R-Escape). A task hands the child over, so the clause runs on one worker while the other may run the task it pushed. Unchecked, the data-race monitor reports the race.
//~ ERROR R-Escape @8
//~ ERROR R-Held @8
//~ UNCHECKED violation data-race
effect Sp { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler H[th: Threads](s: Slots[Unit, once]) for Sp shared strict cross {
    tail spawn(f: fn() -> Unit) { let g = f; slot_push_ready(self.s, task(f)); g() }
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
