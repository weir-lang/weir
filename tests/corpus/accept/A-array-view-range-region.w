// corpus.md §5.W.25 A-array-view-range-region ✅ R-Escape: a range of a slice parameter lends elements of storage the caller owns, which outlives the call, so the function returns it; the control of decision 10050's `Element` walk
// The node `*s[..]` depends on the referent `*s`, no local of `rest`, so neither the body's end nor the parameter check refuses it.
use std::slice::{get as slice_get, range_checked as slice_range};
fn rest<r: region>[p: Panic](s: &Slice[r] Int) -> &{s[1..3]} Slice[r] Int {
    slice_range<Int>[p](s, 1usize, 3usize)
}
fn main[p: Panic]() -> Int {
    let a = [1, 2, 3];
    let v = rest[p](array_view(&a));
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
