// corpus.md §5.R.1 R-cross-idle-worker-reads-task-write ❌ R-Bound, R-Spawn: R-cross-finally-reads-task-write's counter read by each of two workers once `slot_next` finds the table idle; unchecked, no race: an idle table orders the tasks' ends before the read
// Decision 3185 (kills `race.rs` `base_ended` → `()` and `acquire_done` → `()`, decision 2550). The worker that finds the table idle did not run the task, so no `resume` it made returned on the task's strand; what orders the task's tick before its read is the release into the table's ends where the task's base frame completed and the acquisition when `slot_next` finds nothing ready or running. R-Spawn rejects the task's capture of `c` and R-Bound `Duo`'s `t`, which its `par` branches share. Unchecked, value 0 on every path; either mutant reports `read of self.n on thread 3 races with a write on thread 1`.
//~ ERROR R-Bound @32
//~ ERROR R-Spawn @33
//~ UNCHECKED outcome
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
effect Tick { tail op tick() -> Unit; tail op get() -> Int; }
handler Counter(mut n: Int) for Tick shared {
    tail tick() { self.n = self.n +% 1 }
    tail get() { self.n }
}
handler Duo[t: Tick, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    if t.get() == 1 { event("ticked") } else { () };
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc, th: Threads]() -> Int {
    with c = Counter(0) {
        with ex = Duo[c, th](slots[al]()) {
            ex.spawn(|| -> Unit { c.tick() });
            ()
        }
    };
    0
}
