// corpus.md §5.W.3 R-ensures-payload-both-arms ❌ R-EntryFact: `let i = match find(s) { Some(v) => v, None => 100 }` leaves two arms live, so the `match` is no payload's value and `i` is unbounded; run unchecked, `find` answers `None` and the index at 100 fires `fact`
// Only a `match` whose one live arm returns its payload binder stands for the payload (the surface's `?`).
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn find(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 9usize < b.len { Some<usize>(9usize) } else { None<usize>() }
}
fn main() -> u8 {
    let a = array_repeat(7u8, 8usize);
    let s = array_view(&a);
    let i = match find(s) { Some(v) => v, None => 100usize };
    slice_get<u8>(s, i)
}
