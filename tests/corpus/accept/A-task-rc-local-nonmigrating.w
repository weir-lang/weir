// corpus.md §5.H.5 A-task-rc-local-nonmigrating ✅ R-Migrate: a task of a `cross` executor that is not `strict` and runs its tasks on one thread holds its own `Rc` across `yield_now`: nothing migrates it
// Ported from A-spawn-local-rc-local (`spawn_local` under `LocalExecutor`; the `Spawn` stack is gone): the task creates the `Rc` itself, so no non-portable value is captured (draft §6.2 loses only those).
//~ OUTCOME value ()
//~ EVERY value ()
effect T1 { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield_now() -> Unit; }
handler One(s: Slots[Unit, once]) for T1 shared cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
fn main[alloc: Alloc, fr: Free]() -> Unit {
    with io = One(slots[alloc]()) {
        io.spawn(|| -> Unit { let c = rc[alloc](1); io.yield_now() on_abort { destroy[fr] c }; let v = *c; destroy[fr] c; () })
    }
}
