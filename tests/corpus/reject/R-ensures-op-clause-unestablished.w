// corpus.md §5.W.3 R-ensures-op-clause-unestablished ❌ R-EnsureFact: a `tail` op declares `result <= b.len` and its handler's clause returns `x.len + 1`; run unchecked, the performing function indexes the 8-element view at 8 and fires the `fact` monitor at `slice_get`
// A clause's return is judged as a function's (clauses 2, 7), at the returned expression in the handler.
//~ ERROR R-EnsureFact @7
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
effect Count { tail op count(b: &Slice[_] u8) -> usize ensures result <= b.len; }
handler Lies for Count { tail count(x: &Slice[_] u8) { if x.len < 100usize { add_proved(x.len, 1usize) } else { 0usize } } }
fn last[c: Count](b: &Slice[_] u8) -> u8 {
    let n = c.count(b);
    if n < 1usize { return 0u8 } else { () };
    slice_get<u8>(b, sub_proved(n, 1usize))
}
fn main() -> u8 {
    let a = array_repeat(5u8, 8usize);
    let s = array_view(&a);
    with c = Lies { last[c](s) }
}
