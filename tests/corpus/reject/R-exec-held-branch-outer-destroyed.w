// corpus.md §5.R.1 R-exec-held-branch-outer-destroyed ❌ R-Escape

// As R-exec-held-outer-destroyed with the spawn in one branch of an `if`: the task is pending after the join if either path handed it over, so `finally` still runs it after `destroy b` (decision 284). Object-liveness monitor.
//~ ERROR R-Escape @22
//~ UNCHECKED violation object-liveness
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
    with ex = Pool(slots[al]()) {
        if coin() { ex.spawn(|| -> Unit { let w = b.v; event("task") }) } else { () };
        destroy b
    };
    0
}
