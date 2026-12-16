// corpus.md §5.S.2 R-frozen-view-range-read-after-write ❌ R-Loan: an element read through a sub-view `std::slice::range` cut from a shared view of `a`, after `a` was written; a view `ptr_slice` makes from the pointer of a frozen view freezes its slots too
// The write through `m` ends the loan `r` holds of `a` (R-Loan clause 15). Unchecked, `range` makes its view with `ptr_slice` from `slice_ptr(v)`: a pointer taken from a view in a frozen zone is not past a handle (`Value::Ptr::past`), so the sub-view is a borrow made now, and `get`'s `slice_ptr(r)` walks it in its frozen zone (decision 7100): frozen-referent. Before 7100 it read 9.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
use std::slice::{index as slice_get, range as slice_range};
fn main() -> Int {
    let a = [3, 4, 5, 6];
    let r = slice_range<Int>(array_view(&a), 0usize, 2usize);
    let m = array_mut(&mut a, 0usize);
    *m = 9;
    if 0usize < r.len { slice_get<Int>(r, 0usize) } else { 0 }
}
