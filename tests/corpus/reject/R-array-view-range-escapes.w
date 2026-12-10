// corpus.md §5.W.25 R-array-view-range-escapes ❌ R-Escape: a range of an array's view (`std::slice::range`, declared `-> &{s[lo..hi]} …`) depends on the array only through its `Element` node, which ends with the array, so a function cannot return it; run unchecked, the read through the returned view is the `raw` monitor's (decision 10050)
// The call's value carries the node `a[..]` and its loan, not `a`: the body's end judges what that node depends on (R-Disjoint clause 1, R-Escape clause 10). Hole 10050 accepted it.
//~ ERROR R-Escape @8
//~ UNCHECKED violation raw
use std::slice::{get as slice_get, range as slice_range};
fn view() -> &Slice[_] Int {
    let a = [1, 2, 3];
    slice_range<Int>(array_view(&a), 0usize, 3usize)
}
fn main() -> Int {
    let v = view();
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
