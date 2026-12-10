// corpus.md §5.K.18 R-task-fn-with-param ❌ W-Type

// `task(f)` on a `held fn(Int) -> Unit`: a task runs `f()` with no argument. Unchecked, ill-formed. (executor mutation pass; kills `check_task`'s `ps.is_empty()` guard → `true`)
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
effect Ex { tail op spawn(f: held fn(Int) -> Unit) -> Unit; }
handler P(s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn(Int) -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with ex = P(slots[al]()) { ex.spawn(|n: Int| -> Unit { event("t") }); () };
    0
}
