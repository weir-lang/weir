// corpus.md §5.W.3 R-ensures-payload-reassigned ❌ R-EntryFact: `r = Some(100)` between `let r = find(s)` and `match r` forgets the tie of `r`'s payload to the call's, so the arm assumes nothing and, run unchecked, indexes the view at 100 and fires `fact`
// The tie is a fact over `r`'s payload term, which every write to `r`'s slot forgets (R-OverflowFact clause 7).
//~ ERROR R-EntryFact @14
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn find(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() }
}
fn main() -> u8 {
    let a = array_repeat(7u8, 8usize);
    let s = array_view(&a);
    let r = find(s);
    r = Some<usize>(100usize);
    match r { Some(i) => slice_get<u8>(s, i), None => 0u8 }
}
