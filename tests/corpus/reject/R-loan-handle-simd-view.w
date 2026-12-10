// corpus.md §5.S.2 R-loan-handle-simd-view ❌ R-Loan: `simd_store` through an `&mut` view ends a shared loan of an element of the array the view borrows (hole 6581)
// `v` borrows `arr` exclusively; `simd_store(v, …)` writes what argument 1 points to (`write_through_operand`, decision 6581), ending `w`'s loan of `arr` taken by `array_ref`.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main() -> i32 {
    let arr = [1i32, 2i32];
    let v = array_view_mut(&mut arr);
    let w = array_ref(&arr, 0usize);
    simd_store(v, 0usize, simd_splat<Simd[2] i32>(7i32));
    *w
}
