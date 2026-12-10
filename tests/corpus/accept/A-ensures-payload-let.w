// corpus.md §5.W.3 A-ensures-payload-let ✅ R-EnsureFact: `let r = find(s)` and a later `match r` with nothing writing `r` between: the arm binding the payload assumes `find`'s `Some(i) => i < b.len`
// The local's payload term is tied to the call's payload ghost at the `let`; a write to the local forgets the tie as it forgets the local's fields (R-OverflowFact clauses 7–12), and the `match` assumes the facts only while it holds.
//~ OUTCOME value 6
use std::slice::{get as slice_get};
fn find(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 3usize < b.len { Some<usize>(3usize) } else { None<usize>() }
}
fn main() -> u8 {
    let a = array_repeat(6u8, 4usize);
    let s = array_view(&a);
    let r = find(s);
    let k = 1u8;
    match r { Some(i) => slice_get<u8>(s, i), None => k }
}
