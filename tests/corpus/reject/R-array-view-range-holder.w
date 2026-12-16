// corpus.md §5.W.25 R-array-view-range-holder ❌ R-Escape: a local outliving a block may not keep a range of the view of an array the block ends, reported at the store; run unchecked, the read after the block is the `raw` monitor's (decision 10050)
// The holder `v` holds the node `a[..]`, whose storage `a` ends with the inner block; `a` is `copy`, so no later use would catch it (R-Escape clause 9 spares a copy local).
//~ ERROR R-Escape @11
//~ UNCHECKED violation raw
use std::slice::{index as slice_get, range as slice_range};
fn main() -> Int {
    let o = [4, 5, 6];
    let v = array_view(&o);
    {
        let a = [1, 2, 3];
        v = slice_range<Int>(array_view(&a), 0usize, 3usize);
    };
    if 0usize < v.len { slice_get<Int>(v, 0usize) } else { 0 }
}
