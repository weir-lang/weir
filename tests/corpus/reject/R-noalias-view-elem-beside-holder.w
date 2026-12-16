// corpus.md §5.S.6 R-noalias-view-elem-beside-holder ❌ R-Loan: an element `std::slice::index_mut` makes of an array's view handed beside a second `&mut` of the array, each to a marked parameter (decision 9130)
// The element's tag descends from the view's borrow of `n` (`Value::Ptr::via`), not from `g`'s `r`, a borrow of `n` taken after it: unchecked, `g` writes field 0 through `x` and reads it through `r`, and `noalias` fires on `x`. A pointer keeping its view's tag makes what it reaches based on that view, never on another borrow of the same storage.
//~ ERROR R-Loan @10
//~ UNCHECKED violation noalias
use std::slice::{index_mut as elem_mut};
fn g(r: &mut Array[2] Int, x: &mut Int) -> Int { *x = 22; array_get(&*r, 0usize) }
fn main() -> Int {
    let n = [1, 2];
    let e = elem_mut<Int>(array_view_mut(&mut n), 0usize);
    g(&mut n, e)
}
