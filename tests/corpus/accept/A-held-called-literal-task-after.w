// corpus.md §5.K.182 A-held-called-literal-task-after ✅ R-Escape: R-held-called-literal-task-outlives's neighbour: `b` is destroyed after `Pool`'s `with`, whose `finally` has run the task (decision 2661)
//~ OUTCOME value 0
//~ TRACE task, b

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
        f[ex]()
    };
    destroy b;
    0
}
