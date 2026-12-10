// corpus.md §5.S.4 A-loan-shared-after-mut-simd-store-block ✅ value 7: R-loan-shared-ends-mut-simd-store-block's neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200)
// Differs from R-loan-shared-ends-mut-simd-store-block in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 7
fn main[p: Panic]() -> i32 {
    let arr = [1i32, 2i32];
    let v = array_view_mut(&mut arr);
    simd_store[p]({ v }, 0usize, simd_splat<Simd[2] i32>(7i32));
    let w = &arr;
    array_get(w, 0usize)
}
