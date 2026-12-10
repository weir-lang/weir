// corpus.md §5.W.3 R-ensures-payload-other-call ❌ R-EntryFact: the payload of `find(t)` is below `t.len`, 200, not below `s.len`, 8, so indexing `s` by it is unproved; run unchecked, `find` answers 199 and the index fires `fact`
// The atom is over the ghost of the argument's length at that call, so it speaks of no other view.
//~ ERROR R-EntryFact @15
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn find(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 0usize < b.len { Some<usize>(sub_proved(b.len, 1usize)) } else { None<usize>() }
}
fn main() -> u8 {
    let a = array_repeat(7u8, 8usize);
    let s = array_view(&a);
    let big = array_repeat(7u8, 200usize);
    let t = array_view(&big);
    let r = find(t);
    match r { Some(i) => slice_get<u8>(s, i), None => 0u8 }
}
