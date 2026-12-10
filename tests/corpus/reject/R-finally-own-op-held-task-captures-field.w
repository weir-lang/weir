// corpus.md §5.L.5 R-finally-own-op-held-task-captures-field ❌ R-Escape, R-Loan: R-finally-own-op-held-task with a task that also reads `self.b` itself
// Decision 3180 (mutation pass): the task depends on `self.b` both by its capture and by the own capability's `get` clause (`reentry_deps`); the two are one dependence, not two that cancel, so destroying `self.b` while `Pool` may still run the task is R-Escape. The capture is also a borrow of `c`'s state handed to `ex.spawn` (R-Loan). Object-liveness monitor.
//~ ERROR R-Loan @22
//~ ERROR R-Escape @25
//~ UNCHECKED violation object-liveness
struct B: destruct { n: Int } drop { event("b") }
effect Get { tail op get() -> Int; }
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
handler H[al: Alloc](b: B) for Get shared {
    tail get() { self.b.n }
    finally[c] {
        with ex = Pool(slots[al]()) {
            ex.spawn(|| -> Unit { let v = c.get(); let w = self.b.n; event("task") });
            let x = self.b;
            destroy x
        };
        ()
    }
}
fn main[al: Alloc]() -> Int { with c = H[al](B { n: 3 }) { c.get() } }
