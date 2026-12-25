// corpus.md §5.K.207 R-held-task-throws-in-uncalled-closure ❌ R-Held: a task handed over inside a closure that nothing calls throws through a `Throw` of the function around it
// A closure is judged where it is written, called or not: a task takes edges only to its executor.
//~ ERROR R-Held @14
//~ UNCHECKED outcome
effect T { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler X(s: Slots[Unit, once]) for T shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main[al: Alloc, t: Throw]() -> Int {
    let v = || -> Unit { with e = X(slots[al]()) { e.spawn(|| -> Unit { t.throw("e") }) } };
    0
}
