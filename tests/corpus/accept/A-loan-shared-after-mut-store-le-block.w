// corpus.md §5.S.4 A-loan-shared-after-mut-store-le-block ✅ value 7: R-loan-shared-ends-mut-store-le-block's neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200)
// Differs from R-loan-shared-ends-mut-store-le-block in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 7
fn main[p: Panic]() -> u32 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    store_le<u32>[p](array_view_mut({ m }), 0usize, 7u32);
    let w = &b;
    load_le<u32>(array_view(w), 0usize)
}
