// corpus.md §5.W.25 R-array-view-escapes ❌ R-Escape: a view of an array borrows the array, so it cannot outlive it; run unchecked, the read through the view's slots after the array's storage ended is the `raw` monitor's (decision 4350)
// `array_view(&a)` is the block's value and `a` ends with the block; `std::slice::index` then reads slot 0 of the dead array.
//~ ERROR R-Escape @7
//~ UNCHECKED violation raw
use std::slice::{index as slice_get};
fn main() -> Int {
    let v = { let a = [1, 2, 3]; array_view(&a) };
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
