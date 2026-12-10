// corpus.md §5.R.3 R-held-move-borrow-outlives ❌ R-Escape

// The moved `r` borrows the body-local `x`, which ends with the `with` body, before `finally` runs the task: the task depends on what its moved values borrow, a copy local included (decision 1041; cont-capture monitor).
//~ ERROR R-Escape @26
//~ UNCHECKED violation cont-capture
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with ex = Drain(slots[al]()) {
        let x = 5;
        let r = &x;
        ex.spawn(move(r) || -> Unit { let v = *r; event("read") })
    };
    0
}
