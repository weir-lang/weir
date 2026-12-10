// corpus.md §5.L.5 R-finally-own-op-held-task-literal ❌ R-Escape

// As R-finally-own-op-held-task with the hand-over inside a closure literal that `apply` runs: the literal's body leaves the task held through the captured `ex`, and the enclosing `finally` holds it from the literal on (decision 1848), depending on `self.b`, which the own capability's `get` clause reads when the task runs in `Pool`'s `finally` (decision 2660). Object-liveness monitor.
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
            apply(|| -> Unit { ex.spawn(|| -> Unit { let v = c.get(); event("task") }) });
            let x = self.b;
            destroy x
        };
        ()
    }
}
fn apply(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> Int { with c = H[al](B { n: 3 }) { c.get() } }
