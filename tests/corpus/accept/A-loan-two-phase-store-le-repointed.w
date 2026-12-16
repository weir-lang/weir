// corpus.md §5.S.2 A-loan-two-phase-store-le-repointed ✅ value 0: R-loan-two-phase-store-le-later-operand's neighbour, `w` re-pointed at `c` after the store, so the loan the store ends is dead (decision 7776)
// Differs from R-loan-two-phase-store-le-later-operand in one thing: `w = &c` between the store and the read. Taking `w = &b` in a later operand of the two-phase `&mut b` is allowed; only its use after the write is not.
//~ OUTCOME value 0
fn main[p: Panic]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let c: Array[4] u8 = array_repeat(0u8, 4);
    let w = &c;
    store_le<u32>[p](array_view_mut(&mut b), 0usize, { w = &b; 7u32 });
    w = &c;
    load_le<u32>(array_view(w), 0usize)
}
