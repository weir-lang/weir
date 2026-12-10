// corpus.md §5.W.3 R-ensures-payload-arm-lies ❌ R-EnsureFact: `rebuild`'s tail `match` returns `Some(b.len)` from an arm that is a block and `pick`'s from one that is not; each arm is a return judged where it ends, so both are refused, and run unchecked the caller's index at 8 fires `fact`
// A tail `match` delegates its check to each arm (clause 2): an arm left unjudged would return an unproved payload.
//~ ERROR R-EnsureFact @12
//~ ERROR R-EnsureFact @18
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn inner(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() }
}
fn rebuild(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    match inner(b) {
        Some(k) => { Some<usize>(b.len) },
        None => None<usize>(),
    }
}
fn pick(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    match inner(b) {
        Some(k) => Some<usize>(b.len),
        None => None<usize>(),
    }
}
fn main() -> u8 {
    let a = array_repeat(7u8, 8usize);
    let s = array_view(&a);
    let x = match rebuild(s) { Some(i) => slice_get<u8>(s, i), None => 0u8 };
    let y = match pick(s) { Some(i) => slice_get<u8>(s, i), None => 0u8 };
    x +% y
}
