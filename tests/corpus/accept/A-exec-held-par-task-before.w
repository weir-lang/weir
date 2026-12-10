// corpus.md §5.R.1 A-exec-held-par-task-before ✅ R-exec-held-par-two-branches with the task made once, before the clause's `par` (value 1)
// Decision 12800's neighbour: `task(f)` outside the `par` takes the parameter once, and the branches name nothing of it (R-Held clause 1). The one task writes `b.v` once.
//~ OUTCOME value 1
//~ EVERY value 1
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Two[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)); par[th] i in 0..2 { () } }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
struct B: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let p = &mut b;
    with m = Two[th](slots[al]()) {
        m.spawn(|| -> Unit { p.v = p.v +% 1 })
    };
    b.v
}
