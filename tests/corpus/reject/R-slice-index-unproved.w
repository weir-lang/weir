// corpus.md §5.W.9 R-slice-index-unproved ❌ R-EntryFact: `slice_get` with no fact on `s.len`
// Nothing entails `0 < s.len`, and the function declares no `requires`: bind a dominating `if`, or call `slice_get_checked` with a `Panic`.
//~ ERROR R-EntryFact @5
use std::slice::{get as slice_get};
pub fn first(s: &Slice[_] Int) -> Int { slice_get<Int>(s, 0usize) }
fn main() -> Int { 0 }
