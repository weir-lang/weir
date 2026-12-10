// corpus.md §5.W.3 R-ensures-payload-vacuous ❌ R-EntryFact: `never` declares `Some(i) => i < 0`, which only a callee returning no `Some` keeps; its call assumes nothing outside an arm binding the payload, so the caller's index 100 is unproved and, run unchecked, fires `fact`
// A guarded atom is assumed only where its variant's payload is bound: assumed at the call, a contradictory one would prove everything after it.
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn never(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < 0 {
    None<usize>()
}
fn main() -> u8 {
    let a = array_repeat(7u8, 8usize);
    let s = array_view(&a);
    let x = never(s);
    slice_get<u8>(s, 100usize)
}
