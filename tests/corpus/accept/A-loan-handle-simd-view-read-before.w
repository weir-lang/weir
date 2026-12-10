// corpus.md §5.S.2 A-loan-handle-simd-view-read-before ✅ value 9: R-loan-handle-simd-view's neighbour, the element borrow read before the view `simd_store` writes through is taken
// `w`'s loan of `arr` is dead when `array_view_mut(&mut arr)` and then `simd_store(v, …)` write it (decision 6581). Taken while the view lives, `w` would end the view's `&mut arr` (R-Loan clause 14, decision 7182).
//~ OUTCOME value 9
fn main() -> i32 {
    let arr = [1i32, 2i32];
    let w = array_ref(&arr, 1usize);
    let x = *w;
    let v = array_view_mut(&mut arr);
    simd_store(v, 0usize, simd_splat<Simd[2] i32>(7i32));
    x +% array_get(&arr, 0usize)
}
