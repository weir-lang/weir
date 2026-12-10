// corpus.md §5.R.1 R-exec-held-par-two-branches ❌ R-Held: a `cross` executor's `spawn` clause takes its `held` argument with `task(f)` in each branch of a `par` over two branches, so the task runs twice, on two workers (R-Held clause 1; decision 12800)
// Decision 12800 (hole, found by spike: stream SpawnCensus, round r12676). The perform site let the task capture `p = &mut b` as a task that runs once (R-Spawn clause 19); the `par` names `f`, so each branch takes it. Unchecked, the two tasks write `b.v` on two workers (data-race monitor).
//~ ERROR R-Held @7
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Two[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { par[th] i in 0..2 { slot_push_ready(self.s, task(f)) } }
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
