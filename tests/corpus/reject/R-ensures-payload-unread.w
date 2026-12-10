// corpus.md §5.W.3 R-ensures-payload-unread ❌ R-EnsureFact: `pass` declares `Some(i) => i < b.len` and returns its parameter `o`, a value no construction and no callee's `ensures` says anything of; run unchecked, the caller's arm indexes the view at 100 and fires `fact`
// A return that is neither a construction nor a call carrying the variant's payload facts owes a payload no fact reads.
//~ ERROR R-EnsureFact @7
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn pass(o: Option<usize>, b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    o
}
fn main() -> u8 {
    let a = array_repeat(7u8, 8usize);
    let s = array_view(&a);
    match pass(Some<usize>(100usize), s) { Some(i) => slice_get<u8>(s, i), None => 0u8 }
}
