// corpus.md §5.S.4 A-loan-shared-two-phase-byte-set-block ✅ value 7: R-loan-shared-ends-mut-byte-set-block's neighbour, a two-phase operand: `byte_set[p](&mut b, 0usize, byte_at[p](&b, 1usize) +% 7u8)` (decision 7200)
// Differs from R-loan-shared-ends-mut-byte-set-block in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 7
fn main[p: Panic]() -> u8 {
    let b = array_repeat(0u8, 4);
    byte_set[p](array_view_mut(&mut b), 0usize, byte_at[p](array_view(&b), 1usize) +% 7u8);
    byte_at[p](array_view(&b), 0usize)
}
