// corpus.md §5.R.1 A-local-table-finally-write-plain ✅ A-local-tasks-one-worker-plain's neighbour: a non-`cross` handler's `finally` writes its plain state between two runs of its `with` body, which reads it after the second: one worker runs them in its program order (decision 2600)
// Decision 2600 (kills `task_table`'s guard `decl.attrs.dispatch == Dispatch::Cross` mutated to `true`, decision 2550): `Local` is not `cross`, so its table hands out no task and the body runs on the worker's strand, after `finally`'s write of `self.x` (value 1, no strand forked). Were a non-`cross` handler's table a task table, the body's continuation would run on a strand of its own at its first hand-out and acquire only its own clock at the second, not the write `finally` made in between: `read of self.x races with a write`. A-local-tasks-one-worker-plain cannot tell: its two writers are one chain of continuations, all on one strand.
//~ OUTCOME value 1
//~ EVERY value 1
effect E { once op wait() -> Unit; tail op get() -> Int; }
handler Local(s: Slots[Unit, once], mut x: Int) for E {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail get() { self.x }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s);
                self.x = self.x +% 1
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    let r = 0;
    with e = Local(slots[al](), 0) {
        e.wait();
        e.wait();
        r = e.get()
    };
    r
}
