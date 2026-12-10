// corpus.md §5.L R-held-clause-par-runs-child ❌ R-Envelope, R-Held: a `cross` executor's `spawn` clause runs its `held` argument in a `par` over two branches
// A `held` parameter is used only as `task(f)`'s argument (R-Held clause 1; R-Spawn clause 3 for a `Spawn` clause before, decision 6412). Also a call of `f` in the clause takes its edges there (R-Envelope). A task hands the child over, so the clause runs on one worker while the other may run the task it pushed. Unchecked, the data-race monitor reports the race.
//~ ERROR R-Envelope @8
//~ ERROR R-Held @8
//~ UNCHECKED violation data-race
effect Sp { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler H[th: Threads](s: Slots[Unit, once]) for Sp shared strict cross {
    tail spawn(f: fn() -> Unit) { par[th] i in 0..2 { f() } }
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
