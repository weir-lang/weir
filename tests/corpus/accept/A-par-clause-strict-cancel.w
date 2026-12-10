// corpus.md §5.K.18 A-par-clause-strict-cancel ✅ R-Par

// A branch of `par` in a clause of a `strict` handler cancels a task it made: `strict` suspensions stay portable. Outcome value 0. (executor mutation pass; kills `check_clause`'s `strict` `==` → `!=`)
//~ OUTCOME value 0
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P[th: Threads](s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) {
        par[th] i in 0..1 {
            let t = task(f);
            cancel t
        };
        ()
    }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with ex = P[th](slots[al]()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}
