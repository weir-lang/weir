// corpus.md §5.R.1 R-cross-finally-reads-task-write ❌ R-Spawn: a task of a one-worker `cross` executor ticks a plain counter, and the executor's `finally` reads it after the `resume` that ran the task returns; unchecked, no race: the read follows the tick (decisions 2600, 2680)
// Decision 2600 wrote this case for decision 2550's monitor, where a task's run that returned normally left the worker without acquiring the task's strand, so `t.get()` raced with the tick. That edge was wrong (decision 2640): `resume` is a call, and the worker that runs the task knows what it did when the call returns, on any executor, so no schedule on threads races here. R-Spawn still rejects the task's capture of `c`, a non-portable token another worker could reach. Unchecked, the run ends in value 0 on its one path; a monitor whose `leave_cont` no longer joined the strand a run returned on would report the race again (decision 2680).
//~ ERROR R-Spawn @30
//~ UNCHECKED outcome
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
effect Tick { tail op tick() -> Unit; tail op get() -> Int; }
handler Counter(mut n: Int) for Tick shared {
    tail tick() { self.n = self.n +% 1 }
    tail get() { self.n }
}
handler Solo[t: Tick](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                if t.get() == 1 { event("ticked") } else { () };
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with c = Counter(0) {
        with ex = Solo[c](slots[al]()) {
            ex.spawn(|| -> Unit { c.tick() });
            ()
        }
    };
    0
}
