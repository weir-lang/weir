// corpus.md §5.K.18 R-task-in-finally ❌ R-Held

// `task(g)` in `finally` on a local `fn() -> Int` closure: only a clause's `held` parameter makes a task, and `finally`'s `task` is not typed against the `with`'s `Unit` (no W-Type). Static only. (executor mutation pass; kills `check_task`'s `&&` → `||`) `task(g)` in `finally` on a local closure: only a clause's `held` op parameter makes a task (R-Held); `finally` has none, so its `with` type is not compared.
//~ ERROR R-Held @10
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P(s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        let g = || -> Int { 1 };
        let t = task(g);
        cancel t;
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with ex = P(slots[al]()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}
