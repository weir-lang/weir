// corpus.md §5.W.25 R-array-view-const-range-escapes ❌ R-Escape: a `const` array read into a local is that local's storage, so a range of its view ends with the local and a function cannot return it; run unchecked, the read is the `raw` monitor's (decision 10050)
// The surface's `&XS[..]` elaborates to this temporary `t`; an outside author's benchmark program met the hole that way.
//~ ERROR R-Escape @9
//~ UNCHECKED violation raw
use std::slice::{get as slice_get, range as slice_range};
const XS: Array[3] Int = [1, 2, 3];
fn view() -> &Slice[_] Int {
    let t = XS;
    slice_range<Int>(array_view(&t), 0usize, 3usize)
}
fn main() -> Int {
    let v = view();
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
