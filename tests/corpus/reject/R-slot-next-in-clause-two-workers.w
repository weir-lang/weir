// corpus.md §5.K.19 R-slot-next-in-clause-two-workers ❌ R-Par

// --- case ---
// As R-slot-next-in-clause with two workers: both wait in `slot_next` with nothing ready and one task running, so neither is runnable. Unchecked, the run ends `inconclusive deadlock`, not by switching between them until fuel runs out. (executor mutation pass; kills `runnable`'s `delete !`) As R-slot-next-in-clause with two workers: the task's clause waits in `slot_next` on worker 0 while it runs, and worker 1 waits too; neither is runnable (nothing ready, one task running), so the run deadlocks rather than switching between them.
//~ ERROR R-Par @9
//~ UNCHECKED inconclusive deadlock
effect E2 { once op yield_() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P[th: Threads, fal: Alloc](s: Slots[Unit, once]) for E2 shared strict cross {
    once yield_() cont k { if slot_next(self.s) { let j = slot_take(self.s); resume j(()); slot_done(self.s) } else { () }; resume k(()) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { () } };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with p = P[th, al](slots[al]()) { p.spawn(|| -> Unit { p.yield_() }); () };
    0
}
