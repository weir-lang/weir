// corpus.md §5.W.3 A-entry-fact-cycle-requires ✅ R-EntryFact: a recursive walk with `requires i < a.len` declared: the recursive call entails it under its `if`, and `main`'s call by its constants
//~ OUTCOME value 0
use std::slice::{get as slice_get};
fn walk(a: &Slice[_] u8, i: usize, n: usize) -> usize requires i < a.len {
    let x = slice_get<u8>(a, i);
    let j = add_proved(i, 1usize);
    if n < 1usize { 0usize } else { if j < a.len { walk(a, j, sub_proved(n, 1usize)) } else { 0usize } }
}
fn main() -> usize { let b = array_repeat(1u8, 6usize); walk(array_view(&b), 0usize, 7usize) }
