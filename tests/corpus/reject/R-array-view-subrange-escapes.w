// corpus.md §5.W.25 R-array-view-subrange-escapes ❌ R-Escape: a range of a range of an array's view depends on the array through two `Element` nodes, each ending with what it lends from, so a function cannot return it; run unchecked, the read is the `raw` monitor's (decision 10050)
// `s` holds the node `a[..]`; the range of `s` a second node depending on it, so the walk goes through both (`through_elements`).
//~ ERROR R-Escape @9
//~ UNCHECKED violation raw
use std::slice::{get as slice_get, range as slice_range, range_checked as slice_sub};
fn view[p: Panic]() -> &Slice[_] Int {
    let a = [1, 2, 3];
    let s = slice_range<Int>(array_view(&a), 0usize, 3usize);
    slice_sub<Int>[p](s, 1usize, s.len)
}
fn main[p: Panic]() -> Int {
    let v = view[p]();
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
