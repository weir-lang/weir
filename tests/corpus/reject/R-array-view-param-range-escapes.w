// corpus.md §5.W.25 R-array-view-param-range-escapes ❌ R-Escape: a range of the view of a by-value array parameter ends with the parameter, so the function cannot return it; run unchecked, the read is the `raw` monitor's (decision 10050)
// The exit's parameter check (`result_escape`) walks the `Element` node to `a` as the block's end does.
//~ ERROR R-Escape @7
//~ UNCHECKED violation raw
use std::slice::{get as slice_get, range as slice_range};
fn view(a: Array[3] Int) -> &Slice[_] Int {
    slice_range<Int>(array_view(&a), 0usize, 3usize)
}
fn main() -> Int {
    let v = view([1, 2, 3]);
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
