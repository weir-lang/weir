// corpus.md §5.R.1 A-exec-held-par-one-branch ✅ R-exec-held-par-two-branches with a `par` over one branch, which takes the task once (value 1)
// Decision 12800's neighbour: a `par` whose width is 1 runs its branch once, so the take in it is the clause's one (R-Held clause 1), as a `spawn` clause's run in one is (decision 6412).
//~ OUTCOME value 1
//~ EVERY value 1
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Two[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { par[th] i in 0..1 { slot_push_ready(self.s, task(f)) } }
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
