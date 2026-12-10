// corpus.md §5.R.3 A-held-param-tasked-before-abort ✅ R-held-param-abort-untasked's neighbour: the clause makes its `held` parameter a task and hands it to the table before it may abort, so the abort path owes nothing (decision 4553)
// --- shared setup ---
effect Exec { fallible op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    fallible spawn(f: fn() -> Unit) {
        slot_push_ready(self.s, task(f));
        if coin() { abort(()) } else { () }
    }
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
// --- case ---
//~ EVERY value 0
//~ OUTCOME value 0
fn main[al: Alloc]() -> Int {
    with ex = Drain(slots[al]()) { ex.spawn(|| -> Unit { event("t") }) };
    0
}
