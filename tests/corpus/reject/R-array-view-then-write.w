// corpus.md §5.W.25 R-array-view-then-write ❌ R-Loan: a live view lends the whole array, so writing an element through `&mut a` ends the view's loan while it is still read (decision 4350)
// `v` views `a`; `array_replace(&mut a, 0usize, 9)` writes it; `v` is read after.
//~ ERROR R-Loan @9
use std::slice::{index as slice_get};
fn main() -> Int {
    let a = [1, 2, 3];
    let v = array_view(&a);
    let old = array_replace(&mut a, 0usize, 9);
    if 0usize < v.len { slice_get<Int>(v, 0usize) +% old } else { old }
}
