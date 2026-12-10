// corpus.md §5.R.3 R-held-param-abort-untasked ❌ R-Held: a `cross` clause aborts before `task(f)`, so its `held` parameter leaves on the abort path not made a task, as R-held-param-not-tasked's leaves at the clause's end (decision 4553)
// The abort path ends what it leaves as the block's end does (core.md R-Edge clause 5), so a `held` parameter it ends untasked breaks R-Held clause 1, which the clause's end reports; before decision 4553 the abort path called it a needs-drop value (W-ExplicitDrop). Static only (the literal here moves nothing).
//~ ERROR R-Held @8
// --- shared setup ---
effect Exec { fallible op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    fallible spawn(f: fn() -> Unit) {
        if coin() { abort(()) } else { () };
        slot_push_ready(self.s, task(f))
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
fn main[al: Alloc]() -> Int {
    with ex = Drain(slots[al]()) { ex.spawn(|| -> Unit { event("t") }) };
    0
}
