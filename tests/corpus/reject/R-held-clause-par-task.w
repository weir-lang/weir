// corpus.md §5.L R-held-clause-par-task ❌ R-Held: a `cross` executor's `spawn` clause hands its `held` argument to `task(f)` in each branch of a `par` over two branches
// A `par` the facts do not hold to one branch takes none, since its literal may own moved captures and its perform site checked a task that runs once (R-Held clause 1; R-Spawn clause 3 for `elsewhere` before, decision 6412; the census hole `held-task-in-par`, spikes/r12676-spawncensus/holes/). A task hands the child over, so the clause runs on one worker while the other may run the task it pushed. Unchecked, the data-race monitor reports the race.
//~ ERROR R-Held @7
//~ UNCHECKED violation data-race
effect Sp { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler H[th: Threads](s: Slots[Unit, once]) for Sp shared strict cross {
    tail spawn(f: fn() -> Unit) { par[th] i in 0..2 { slot_push_ready(self.s, task(f)) } }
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
