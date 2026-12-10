// corpus.md §5.L.5 A-finally-held-task-literal-no-own-op ✅ R-finally-own-op-held-task-literal's neighbour: the task performs on no capability of this handler, so it depends on no `self` field and `finally` may destroy `self.b` before `Pool`'s `with` ends (decision 2660)
//~ OUTCOME value 3
//~ TRACE b, task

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
            apply(|| -> Unit { ex.spawn(|| -> Unit { event("task") }) });
            let x = self.b;
            destroy x
        };
        ()
    }
}
fn apply(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> Int { with c = H[al](B { n: 3 }) { c.get() } }
