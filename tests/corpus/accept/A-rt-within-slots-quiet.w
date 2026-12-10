// corpus.md §5.E A-rt-within-slots-quiet ✅ `within names only {}` blocks in an executor's clauses and `finally` around the slot built-ins and queue operations that run no backing
// Neighbour of R-rt-within-slots-new and R-rt-within-task-frame: the task is made and the slot opened outside the blocks; `push`, `pop` and `slot_wake` take no chunk (R-FrameAlloc clause 1), so the blocks run nothing from outside (decision 6300). Trace `task`.
//~ OUTCOME value ()
//~ TRACE task
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; tail op kick() -> Unit; }
handler Loop(s: Slots[Unit, once], mut q: Queue[Unit, once]) for Exec shared cross {
    tail spawn(f: fn() -> Unit) { let t = task(f); within names only {} edges {} { push(self.q, t) } }
    tail kick() { let k = within names only {} edges {} { pop(self.q) }; resume k(()) }
    finally {
        let w = slot_new(self.s);
        let woke = within names only {} edges {} { slot_wake(self.s, w) };
        drop_empty(self.q);
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Unit {
    with ex = Loop(slots[al](), queue()) {
        ex.spawn(|| -> Unit { event("task") });
        ex.kick()
    }
}
