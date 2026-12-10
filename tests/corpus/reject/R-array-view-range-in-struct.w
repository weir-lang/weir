// corpus.md §5.W.25 R-array-view-range-in-struct ❌ R-Escape: a struct holding a range of an array's view holds the array through the range's `Element` node, so a function cannot return it; run unchecked, the read through the field is the `raw` monitor's (decision 10050)
// `H { s: … }` carries the call's origins, the node `a[..]` among them, which ends with `a` (R-Disjoint clause 1, R-Escape clause 10).
//~ ERROR R-Escape @9
//~ UNCHECKED violation raw
use std::slice::{get as slice_get, range as slice_range};
struct H<T>: forget { s: T }
fn hold() -> H<&Slice[_] Int> {
    let a = [1, 2, 3];
    H<&Slice[_] Int> { s: slice_range<Int>(array_view(&a), 0usize, 3usize) }
}
fn main() -> Int {
    let h = hold();
    let v = h.s;
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
