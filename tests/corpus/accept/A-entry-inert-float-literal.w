// corpus.md §5.W.3 A-entry-inert-float-literal ✅ R-EntryFact: `slice_replace(&mut *out, i, 1.5)` and `slice_replace(&mut *out, i, fneg(1.5))` under `requires i < out.len`: a float literal runs no code, as an integer literal does
// Evaluating a literal of any kind writes nothing and `fneg` is a quiet built-in, so the arguments are inert and `i < out.len` stands for `replace_at`'s `i < s.len`. Before decision 4430 a float literal was missing from the inert forms, so the surface's `out[i] = 1.0` was R-EntryFact ("evaluating the arguments may change what it names"). 1.5 + -1.5 + 2.5 is 2.5.
//~ OUTCOME value 2.5
use std::slice::{replace_at as slice_replace};
fn put(out: &mut Slice[_] f64, i: usize) -> Unit requires i < out.len {
    let old = slice_replace<f64>(&mut *out, i, 1.5);
}
fn neg(out: &mut Slice[_] f64, i: usize) -> Unit requires i < out.len {
    let old = slice_replace<f64>(&mut *out, i, fneg(1.5));
}
fn main() -> f64 {
    let a = array_repeat(2.5, 3usize);
    put(array_view_mut(&mut a), 0usize);
    neg(array_view_mut(&mut a), 1usize);
    fadd(fadd(array_get(&a, 0usize), array_get(&a, 1usize)), array_get(&a, 2usize))
}
//| fn put(out: &mut [f64], i: usize) requires i < out.len() { out[i] = 1.5; }
//| fn neg(out: &mut [f64], i: usize) requires i < out.len() { out[i] = -1.5; }
