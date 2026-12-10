// corpus.md §5.X.1 R-framealloc-refuse-slots ❌ R-FrameAlloc: a `Slots` table backed by an `Alloc` whose `alloc` may refuse
//
// `task(f)` takes the task's frame chunk from the table's backing (R-FrameAlloc clause 1) inside a `tail` clause, which takes no A edge, so the backing's `alloc` is `tail` (clause 13), asked at `slots[r]()`. Unchecked, `task(f)` runs `Refuse`'s clause, whose abort leaves the allocator's nested run: ill-formed.
//~ ERROR R-FrameAlloc @19
//~ UNCHECKED ill-formed
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
handler Refuse for Alloc shared { fallible alloc(l: Layout) { event("refused"); abort(()) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main() -> Int {
    with r = Refuse {
        with ex = Solo(slots[r]()) { ex.spawn(|| -> Unit { event("t") }) }
    };
    0
}
