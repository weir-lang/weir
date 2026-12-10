// corpus.md §5.W.3 R-ensures-op-arg-term-written ❌ R-EntryFact: a perform hands the op `m`, then its second argument assigns `m` a shorter view, so after the arguments `m.len` is no longer the length the clause saw and the count bounds nothing; run unchecked, it indexes the 2-element view at 6 and fires the `fact` monitor
// A perform assumes the op's atoms only where evaluating its arguments writes nothing, as a call does (clauses 3, 7): read after the arguments, `m.len` would bound the count by the new view's length.
//~ ERROR R-EntryFact @12
//~ UNCHECKED violation fact
use std::slice::{get as slice_get};
effect Count { tail op count(b: &Slice[_] u8, k: usize) -> usize ensures result <= b.len; }
handler Arg for Count { tail count(x: &Slice[_] u8, k: usize) { if k <= x.len { k } else { 0usize } } }
fn last[c: Count](b: &Slice[_] u8, w: &Slice[_] u8) -> u8 {
    let m = w;
    let n = c.count(m, { m = b; 7usize });
    if n < 1usize { return 0u8 } else { () };
    slice_get<u8>(m, sub_proved(n, 1usize))
}
fn main() -> u8 {
    let a = array_repeat(5u8, 2usize);
    let z = array_repeat(5u8, 9usize);
    with c = Arg { last[c](array_view(&a), array_view(&z)) }
}
