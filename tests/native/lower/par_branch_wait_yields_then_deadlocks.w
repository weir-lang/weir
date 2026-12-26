// Under `--sequential-par` a branch waiting in `slot_next` (a task still running, none ready)
// hands the run token to the other, and once neither can go on the run ends `inconclusive
// deadlock`; on threads both branches block and the run ends the same way, as every interpreter
// interleaving of this program does.
// Replaces tests/native.rs `par_branch_wait_yields_then_deadlocks`.
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()) } else { () };
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with ex = Pool[th](slots[al]()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}

//> outcome: inconclusive (deadlock)
//> trace: t
