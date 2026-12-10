// corpus.md §5.L R-held-clause-task-loop ❌ R-Held, W-Move: a `cross` executor's `spawn` clause hands its `held` argument to `task(f)` in a `loop`: the next iteration takes it again
// In a clause of a `cross` handler `task(f)` takes the parameter exactly once on every path (R-Held clause 1; R-Spawn clause 3 for `elsewhere` before, decision 6412). Also `task(f)` moves `f` (W-Move). A task hands the child over, so the clause runs on one worker while the other may run the task it pushed. Unchecked, the data-race monitor reports the race.
//~ ERROR R-Held @8
//~ ERROR W-Move @8
//~ UNCHECKED violation data-race
effect Sp { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler H[th: Threads](s: Slots[Unit, once]) for Sp shared strict cross {
    tail spawn(f: fn() -> Unit) { let i = 0; loop { if i == 2 { break } else { () }; slot_push_ready(self.s, task(f)); i = i +% 1 } }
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
