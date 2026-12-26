// corpus.md §5.K.208 R-loan-a-view-read-after-an-element-is-lent-mutably ❌ R-Loan: `v` views `a`, an element of `a` is lent `&mut`, and the vector is read through `v`
// Found by breaking the self-hosted check: with a mutant of `result` (handing.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
fn main[p: Panic]() -> i32 {
    let a = [3i32];
    let v = array_view(&a);
    let m = array_mut(&mut a, 0);
    let w = simd_load<Simd[2] i32>[p](v, 0usize);
    0
}
