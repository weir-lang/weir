// corpus.md §5.K.18 R-task-local-closure ❌ R-Held

// `task(g)` in a `cross` clause on a local closure instead of its `held` parameter. Static only. (executor mutation pass; kills `check_task`'s `c.held.contains(x)` guard → `true`) `task(g)` in a `cross` clause on a local closure instead of the `held` parameter `f` (R-Held).
//~ ERROR R-Held @10
//~ ERROR R-Held @8
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P(s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) {
        let g = || -> Unit { () };
        slot_push_ready(self.s, task(g))
    }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with ex = P(slots[al]()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}
