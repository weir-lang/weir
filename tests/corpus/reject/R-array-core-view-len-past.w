// corpus.md §5.W.25 R-array-core-view-len-past ❌ R-EntryFact: a view's length is its array's `n` and no more, so `range(s, 2, 5)` of a view of four elements fails `hi <= s.len`
// Unchecked, `range` entered with `hi` past the length fires `fact`.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
use std::slice::{range as slice_range};
fn main() -> Int {
    let a = [1, 2, 3, 4];
    let s = array_view(&a);
    let r = slice_range<Int>(s, 2usize, 5usize);
    0
}
