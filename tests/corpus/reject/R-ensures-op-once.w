// corpus.md §5.W.3 R-ensures-op-once ❌ W-Type, R-EntryFact: a `once` op declares `result <= b.len`; its result is what a continuation is resumed with, which a clause may keep and resume from another clause, where the op's parameters are no terms; the perform's count bounds nothing, so indexing by it is R-EntryFact
// Only a `tail` or `fallible` op takes `ensures` (clause 7; decision 11583), and only theirs are a promise a clause owes and a perform assumes.
//~ ERROR W-Type @6
//~ ERROR R-EntryFact @11
use std::slice::{get as slice_get};
effect Ask { once op ask(b: &Slice[_] u8) -> usize ensures result <= b.len; }
handler All for Ask { once ask(x: &Slice[_] u8) cont k { resume k(x.len) } }
fn last[c: Ask](b: &Slice[_] u8) -> u8 {
    let n = c.ask(b);
    if n < 1usize { return 0u8 } else { () };
    slice_get<u8>(b, sub_proved(n, 1usize))
}
fn main() -> u8 {
    let a = array_repeat(5u8, 8usize);
    with c = All { last[c](array_view(&a)) }
}
