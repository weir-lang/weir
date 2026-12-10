// corpus.md §5.J R-alias-supply-slots-backing-refusing ❌ R-FrameAlloc: R-alias-supply-slots-backing-root with the table backed by a `shared` allocator whose `alloc` refuses
// Was A-alias-supply-slots-backing-quiet, accepted with value 1 (decision 5140): `Refuse` never blocks, so `Drain`'s clause row is `{Alloc, diverge}`, within `soft`. A task's frame is now a chunk taken by the backing's `alloc` (R-FrameAlloc clause 1), which runs where no A edge is charged, so the backing's `alloc` is `tail` (clause 13) and `Refuse`'s `fallible` one is rejected at `slots[r]()` (decision 5481). Weir has no allocator that serves storage without blocking and is a portable token (`FixedBuffer`, an arena or pool owner's token are not, R-FrameAlloc clause 4), so no table is accepted under such an alias. Unchecked, `task(f)` runs `Refuse`'s clause, whose abort leaves the allocator's nested run: ill-formed.
//~ ERROR R-FrameAlloc @17
//~ UNCHECKED ill-formed
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
handler Refuse for Alloc shared { fallible alloc(l: Layout) { abort(0) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
limit soft = names only {Exec, Alloc} ground {diverge};
fn rt[ex: Exec portable migrates cross]() -> Unit within soft { ex.spawn(|| -> Unit { () }) }
fn main() -> Int {
    with r = Refuse { with ex = Drain(slots[r]()) { rt[ex]() }; 1 }
}
