// corpus.md §5.R.3 R-held-param-not-tasked ❌ R-Held

// A `cross` clause drops its `held` parameter without `task(f)`: a literal with a move list would leak what it owns. Static only (the literal here moves nothing).
//~ ERROR R-Held @7
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { () }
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
    with ex = Drain(slots[al]()) { ex.spawn(|| -> Unit { event("t") }) };
    0
}
