// corpus.md §5.W.3 R-ensures-payload-unestablished ❌ R-EnsureFact: `bad` declares `Some(i) => i < b.len` and returns `Some(b.len)`; run unchecked, the caller's arm indexes the 8-element view at 8 and fires the `fact` monitor at `slice_get`
// A construction of the guarded variant owes the atom of its payload, judged as a returned value is (clauses 2, 5).
//~ ERROR R-EnsureFact @7
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn bad(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    Some<usize>(b.len)
}
fn main() -> u8 {
    let a = array_repeat(7u8, 8usize);
    let s = array_view(&a);
    match bad(s) { Some(i) => slice_get<u8>(s, i), None => 0u8 }
}
