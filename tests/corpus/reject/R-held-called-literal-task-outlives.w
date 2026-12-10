// corpus.md §5.K.182 R-held-called-literal-task-outlives ❌ R-Escape: `f`, called by name, hands `Pool` a task reading `b`; its bound `e: inside(captures)` holds since `b` is bound outside the `with`, but the body destroys `b` while the task waits for `Pool`'s `finally`
// Decision 2661: a closure called by name binds its capability parameters to the instances its call supplies, and a task it hands over is a child of the scope binding the instance (`ex`'s `with`), not of that parameter scope, which ends with the call.
//~ ERROR R-Escape @22
//~ UNCHECKED violation object-liveness
struct B: destruct { n: Int } drop { event("b") }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    let b = B { n: 3 };
    with ex = Pool(slots[al]()) {
        let f = fn[e: Exec inside(captures)] || -> Unit { e.spawn(|| -> Unit { let v = b.n; event("task") }) };
        f[ex]();
        destroy b
    };
    0
}
