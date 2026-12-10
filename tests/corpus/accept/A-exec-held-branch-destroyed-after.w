// corpus.md §5.R.1 A-exec-held-branch-destroyed-after ✅ R-exec-held-branch-outer-destroyed and R-exec-held-loop-outer-destroyed's neighbour: `b` is destroyed after the `with`, once `finally` has run the tasks a branch and a loop handed over (decision 284)
//~ OUTCOME value 0

struct B: destruct { v: Int } drop { event("drop") }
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
    let b = B { v: 5 };
    let go = true;
    with ex = Pool(slots[al]()) {
        if coin() { ex.spawn(|| -> Unit { let w = b.v; event("task") }) } else { () };
        loop {
            if go { ex.spawn(|| -> Unit { let w = b.v; event("again") }); go = false } else { break }
        };
        ()
    };
    destroy b;
    0
}
