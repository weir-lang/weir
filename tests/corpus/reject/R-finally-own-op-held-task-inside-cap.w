// corpus.md §5.L.5 R-finally-own-op-held-task-inside-cap ❌ R-Escape

// As R-finally-own-op-held-task with the hand-over in a callee: `go`'s bound says `e` is inside `g` (decision 1820), so its task may perform on the `c` supplied for `g` until `Pool`'s `finally`, and in `finally` that is the own capability, whose `get` clause reads `self.b`: the call holds a task depending on it (decision 2660). Object-liveness monitor.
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
            go[c, ex]();
            let x = self.b;
            destroy x
        };
        ()
    }
}
fn go[g: Get, e: Exec]() -> Unit { e.spawn(|| -> Unit { let v = g.get(); event("task") }) }
fn main[al: Alloc]() -> Int { with c = H[al](B { n: 3 }) { c.get() } }
