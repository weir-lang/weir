// corpus.md §5.W.3 A-ensures-op-tail ✅ R-EnsureFact: a `tail` op declares `result <= b.len`; its handler's clause returns the view's length, and the function performing it indexes the view by the count less one with no test
// A `tail` clause's returns owe the op's atoms over its own parameters, bound by position, and a perform assumes them over its arguments as a call does (clause 7).
//~ OUTCOME value 5
use std::slice::{get as slice_get};
effect Count { tail op count(b: &Slice[_] u8) -> usize ensures result <= b.len; }
handler Whole for Count { tail count(x: &Slice[_] u8) { x.len } }
fn last[c: Count](b: &Slice[_] u8) -> u8 {
    let n = c.count(b);
    if n < 1usize { return 0u8 } else { () };
    slice_get<u8>(b, sub_proved(n, 1usize))
}
fn main() -> u8 {
    let a = array_repeat(5u8, 8usize);
    let s = array_view(&a);
    with c = Whole { last[c](s) }
}
