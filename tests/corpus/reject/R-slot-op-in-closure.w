// corpus.md §5.K.18 R-slot-op-in-closure ❌ R-ContCapture

// `slot_new(self.s)` in a closure inside a clause: `self.s` crossed the closure boundary, so the closure does not own it. Static only. (executor mutation pass; kills `check_slot_op`'s `&&` → `||`) `slot_new(self.s)` in a closure inside a clause: continuation-table built-ins are written directly in the clauses and `finally`; a closure owns no table (R-ContCapture).
//~ ERROR R-ContCapture @8
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P(s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) {
        let g = || -> Waker { slot_new(self.s) };
        slot_push_ready(self.s, task(f))
    }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with ex = P(slots[al]()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}
