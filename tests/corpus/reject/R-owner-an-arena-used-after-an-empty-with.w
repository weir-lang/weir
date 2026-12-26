// corpus.md §5.K.208 R-owner-an-arena-used-after-an-empty-with ❌ R-Owner: `s` was moved into a `with` whose block is empty, and its `alloc` is performed after it
// Found by breaking the self-hosted interpreter: with a mutant of `activated` (flow.weir) it ended otherwise, and no other case showed it.
//~ ERROR R-Owner @8
//~ UNCHECKED violation ambient
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    with s {};
    let b = alloc_raw<u8>[s.alloc](0);
    0
}
