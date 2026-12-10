// corpus.md §5.W.3 A-ensures-payload-forwarded ✅ R-EnsureFact: `outer` returns `inner`'s call, whose own `Some(i) => i < b.len` its payload ghost carries, and `arms` returns each arm of a tail `match` of it, `Some(k)` judged with `k`'s facts in the arm
// A returned call owes the atom over its payload's ghost, given the callee's facts; a tail `match` is judged at each arm's tail, as a tail `if` is at its branches'.
//~ OUTCOME value 4
use std::slice::{get as slice_get};
fn inner(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 1usize < b.len { Some<usize>(1usize) } else { None<usize>() }
}
fn outer(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    inner(b)
}
fn arms(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    match inner(b) {
        Some(k) => Some<usize>(k),
        None => None<usize>(),
    }
}
fn main() -> u8 {
    let a = array_repeat(2u8, 4usize);
    let s = array_view(&a);
    let x = match outer(s) { Some(i) => slice_get<u8>(s, i), None => 0u8 };
    let y = match arms(s) { Some(i) => slice_get<u8>(s, i), None => 0u8 };
    x +% y
}
