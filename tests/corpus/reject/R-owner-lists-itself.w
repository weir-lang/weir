// corpus.md §5.K.208 R-owner-lists-itself ❌ R-Owner: the second `b` moves the arena that the first is to allocate in; what the call answers has no type, so the next line, whose type would not fit, is told nothing
// Found by breaking the self-hosted check: with a mutant of `alloc_ref` (owner.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Owner @9
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let b = arena[al]();
    let a = b;
    let b = tracked_arena[al]();
    let y = alloc_ref(b, b);
    let z: Ref[a] Ref[b] Int = y;
    0
}
