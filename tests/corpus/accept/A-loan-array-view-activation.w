// corpus.md §5.S.4 A-loan-array-view-activation ✅ R-Loan × R-Footprint: a callee writes through an array view after a later argument reads a shared borrow of the same array (decision 14974)
// Unlike R-loan-array-view-activation only the byte value, not the shared borrow, reaches the call.
//~ OUTCOME value 2
fn put[p: Panic](s: &mut Slice u8, x: u8) -> Unit { byte_set[p](s, 0usize, x) }
fn main[p: Panic]() -> u8 {
    let b = [1u8, 2u8];
    let v = &b;
    put[p](array_view_mut(&mut b), array_get(v, 1usize));
    array_get(&b, 0usize)
}
