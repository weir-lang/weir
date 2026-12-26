// corpus.md §5.K.208 R-loan-a-lane-load-through-a-view-of-a-written-array ❌ R-Loan: `v` views `a`, `m` borrows an element of it `&mut`, and the vector load reads through `v` after
// Found by breaking the self-hosted check: with a mutant of `result` (handing.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
fn main[p: Panic]() -> i32 {
    let a = [2i32, 3i32];
    let v = array_view(&a);
    let m = array_mut(&mut a, 0);
    let w = simd_load<Simd[2] i32>[p](v, 0usize);
    0
}
