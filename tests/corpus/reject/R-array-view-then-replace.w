// corpus.md §5.W.25 R-array-view-then-replace ❌ R-Loan: R-array-view-then-write with the array replaced whole by `replace`: the write ends the view's loan while the view is still read (decision 4865)
// `v` views `a`; `replace(&mut a, [4, 5, 6])` returns a copy of the old elements and overwrites them; `v` is read after. Unchecked, `replace` writes the elements in place, as an assignment does, and the read through `v` is of one it froze (decision 16652): before decision 4865 the view read the old element.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
use std::slice::{index as slice_get};
fn main() -> Int {
    let a = [1, 2, 3];
    let v = array_view(&a);
    let old = replace(&mut a, [4, 5, 6]);
    if 0usize < v.len { slice_get<Int>(v, 0usize) +% array_get(&old, 0usize) } else { 9 }
}
