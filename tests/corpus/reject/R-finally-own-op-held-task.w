// corpus.md §5.L.5 R-finally-own-op-held-task ❌ R-Escape

// As R-finally-own-op-deferred-child with a `held` task of a `Pool` installed in `finally`: `Pool`'s `finally` runs the task, whose `c.get()` reads `self.b`, after `finally` destroyed it (decision 286). Object-liveness monitor.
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
            ex.spawn(|| -> Unit { let v = c.get(); event("task") });
            let x = self.b;
            destroy x
        };
        ()
    }
}
fn main[al: Alloc]() -> Int { with c = H[al](B { n: 3 }) { c.get() } }
