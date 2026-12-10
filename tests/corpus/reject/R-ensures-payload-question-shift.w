// corpus.md §5.W.3 R-ensures-payload-question-shift ❌ R-EntryFact: `let i = match find(b) { Some(v) => v + 1, None => return … }` has one live arm, but it returns `v + 1`, not its binder, so the `match` is no payload's value and `i < b.len` is unproved; run unchecked, `find` answers 3 of 4 and the index at 4 fires `fact`
// Only an arm returning its binder itself makes the `match` stand for the payload's ghost (clause 5).
//~ ERROR R-EntryFact @14
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
fn find(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 0usize < b.len { Some<usize>(sub_proved(b.len, 1usize)) } else { None<usize>() }
}
fn at(b: &Slice[_] u8) -> Option<u8> {
    let i = match find(b) {
        Some(v) => add_proved(v, 1usize),
        None => return None<u8>(),
    };
    Some<u8>(slice_get<u8>(b, i))
}
fn main() -> u8 {
    let a = array_repeat(7u8, 4usize);
    match at(array_view(&a)) { Some(x) => x, None => 0u8 }
}
