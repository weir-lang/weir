// corpus.md §5.S.2 R-loan-handle-store-le ❌ R-Loan: `store_le` through an `&mut Slice u8` ends a shared loan of the bytes live across it (hole 6581)
// `store_le(m, …)` writes what `m` points to (`write_through_operand`, decision 6581), ending `w`'s loan `&b` read by `load_le` after it.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main() -> u32 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &b;
    store_le<u32>(array_view_mut(m), 0usize, 7u32);
    load_le<u32>(array_view(w), 0usize)
}
