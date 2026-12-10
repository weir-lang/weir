// corpus.md §5.W.3 R-ensures-payload-written-through ❌ R-EntryFact: `w(&mut r)` writes `r`'s payload through the borrow between `let r = find(s)` and `match r`; the call forgets the tie by its footprint, and, run unchecked, the arm indexes the view at 100 and fires `fact`
// What an `&mut` argument's callee may write is forgotten as for a field (R-OverflowFact clauses 9–10), the payload term included.
//~ ERROR R-EntryFact @17
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn find(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() }
}
fn w(o: &mut Option<usize>) -> Unit {
    match &mut *o { Some(p) => { *p = 100usize }, None => () }
}
fn main() -> u8 {
    let a = array_repeat(7u8, 8usize);
    let s = array_view(&a);
    let r = find(s);
    w(&mut r);
    match r { Some(i) => slice_get<u8>(s, i), None => 0u8 }
}
