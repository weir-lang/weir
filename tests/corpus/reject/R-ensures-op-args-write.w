// corpus.md §5.W.3 R-ensures-op-args-write ❌ R-EntryFact: a perform whose argument block assigns the local it hands the op assumes none of the op's result facts, so the count bounds neither view; run unchecked, it indexes the 2-element view by the longer one's count and fires the `fact` monitor
// A perform assumes the op's atoms only where evaluating its arguments writes nothing, as a call does (clauses 3, 7).
//~ ERROR R-EntryFact @12
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
effect Count { tail op count(b: &Slice[_] u8, k: usize) -> usize ensures result <= b.len; }
handler Arg for Count { tail count(x: &Slice[_] u8, k: usize) { if k <= x.len { k } else { 0usize } } }
fn last[c: Count](b: &Slice[_] u8, w: &Slice[_] u8) -> u8 {
    let m = b;
    let n = c.count({ m = w; m }, 7usize);
    if n < 1usize { return 0u8 } else { () };
    slice_get<u8>(b, sub_proved(n, 1usize))
}
fn main() -> u8 {
    let a = array_repeat(5u8, 2usize);
    let z = array_repeat(5u8, 9usize);
    with c = Arg { last[c](array_view(&a), array_view(&z)) }
}
