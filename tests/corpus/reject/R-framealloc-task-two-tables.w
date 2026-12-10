// corpus.md §5.X.1 R-framealloc-task-two-tables ❌ R-FrameAlloc
//
// `task(f)` takes its frame from its handler's table, and `Two` has two (R-FrameAlloc clause 2). Static only.
//~ ERROR R-FrameAlloc @7
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Two(s: Slots[Unit, once], r: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s);
        slot_drop(self.r)
    }
}
fn main[al: Alloc]() -> Int {
    with ex = Two(slots[al](), slots[al]()) { ex.spawn(|| -> Unit { event("a") }) };
    0
}
