// corpus.md §5.R.3 R-slot-next-in-clause ❌ R-Par

// `slot_next`, `slot_take` and `slot_done` in a clause: the clause runs inside one of the tasks `slot_next` waits for. Unchecked, the run ends `inconclusive deadlock`. `slot_next` in a clause: the clause runs inside one of the tasks `slot_next` waits for (R-Par). Unchecked, both workers end up waiting.
//~ ERROR R-Par @8
//~ UNCHECKED inconclusive deadlock
effect E2 { once op yield_() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P[th: Threads, fal: Alloc](s: Slots[Unit, once]) for E2 shared strict cross {
    once yield_() cont k { if slot_next(self.s) { let j = slot_take(self.s); resume j(()); slot_done(self.s) } else { () }; resume k(()) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { () } };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with p = P[th, al](slots[al]()) { p.spawn(|| -> Unit { p.yield_() }); () };
    0
}
