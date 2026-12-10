// corpus.md §5.W.1 A-fact-add-pair-bounds ✅ R-EntryFact: `let e = add[p](i, w)` is at least each operand plus the other's lower bound, so in a `pub fn` declaring no entry fact `e < xs.len` proves `take`'s `k < xs.len` at `w`
// `i + w` relates two variables, no value of the fragment; trapping `add[p]` returns only with the exact sum, and the facts where it is bound give `i >= 0` (its type's range), so `w <= e` holds of the local (decision 4431), and the branch's `e < xs.len` gives `w < xs.len`. `at(xs, 1, 2)` reads `xs[2]`: value 30.
//~ OUTCOME value 30
use std::slice::{get as slice_get};
fn take(xs: &Slice[_] Int, k: usize) -> Int requires k < xs.len {
    slice_get<Int>(xs, k)
}
pub fn at[p: Panic](xs: &Slice[_] Int, i: usize, w: usize) -> Int {
    let e = add[p](i, w);
    if e < xs.len { take(xs, w) } else { 0 }
}
fn main[p: Panic]() -> Int {
    let xs = [10, 20, 30, 40];
    at[p](array_view(&xs), 1usize, 2usize)
}
//| fn take(xs: &[Int], k: usize) -> Int requires k < xs.len() { xs[k] }
//| pub fn at(xs: &[Int], i: usize, w: usize) -> Int with Panic {
//|     let e = i + w;
//|     if e < xs.len() { take(xs, w) } else { 0 }
//| }
