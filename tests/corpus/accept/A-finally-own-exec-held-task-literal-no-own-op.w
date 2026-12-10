// corpus.md §5.L.5 A-finally-own-exec-held-task-literal-no-own-op ✅ R-finally-own-exec-held-task-literal's neighbour: the task performs on no capability, so in `finally` it depends on no `self` field, and `P`'s `finally` hands it to itself through the literal and runs it before destroying `self.b`
// Value 0, trace `task, b`.
struct B: destruct { n: Int } drop { event("b") }
effect ExecGet { tail op spawn(f: held fn() -> Unit) -> Unit; tail op get() -> Int; }
handler P(s: Slots[Unit, once], b: B) for ExecGet shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    tail get() { self.b.n }
    finally[c] {
        apply(|| -> Unit { c.spawn(|| -> Unit { event("task") }) });
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s);
        let x = self.b;
        destroy x
    }
}
fn apply(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> Int { with c = P(slots[al](), B { n: 3 }) { let v = c.get(); () }; 0 }
