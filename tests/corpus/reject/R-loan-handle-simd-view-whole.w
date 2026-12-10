// corpus.md §5.S.2 R-loan-handle-simd-view-whole ❌ R-Loan: `simd_store` through an `&mut` view ends a shared loan of the whole array the view borrows (hole 6581)
// As R-loan-handle-simd-view, the shared loan `w = &arr` read by `array_get` after the store (decision 6581).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main() -> i32 {
    let arr = [1i32, 2i32];
    let v = array_view_mut(&mut arr);
    let w = &arr;
    simd_store(v, 0usize, simd_splat<Simd[2] i32>(7i32));
    array_get(w, 0usize)
}
