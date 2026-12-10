// corpus.md §5.S.6 R-noalias-view-array-record-replaced ❌ R-Loan: an array's view of records handed beside a closure replacing a record of the array (decision 10586)
// `g`'s `s` is a view of `n` (`Slot::RawSlice` of an array's view), a footprint's stretch; `f()` replaces element 0 (`array_replace`, a store to the slot over a record), after which the slot's share is computed again (`Na::stored`, `Na::fill`). Unchecked, the new record's fields were written by another route, and `g` reads `x` through `s`: `noalias` on `s`, which a stale share would miss.
//~ ERROR R-Loan @18
//~ UNCHECKED violation noalias
use std::slice::{get_ref_checked as elem_ref};
struct P: forget copy { x: Int, y: Int }
fn put(n: &mut Array[2] P) -> Unit { let old = array_replace(n, 0usize, P { x: 5, y: 5 }); }
fn g[p: Panic](s: &mut Slice[_] P, f: fn() -> Unit) -> Int {
    let e = elem_ref<P>[p](&*s, 1usize);
    let a = e.x;
    f();
    let d = elem_ref<P>[p](&*s, 0usize);
    a +% d.x
}
fn main[p: Panic]() -> Int {
    let n = [P { x: 0, y: 0 }, P { x: 1, y: 1 }];
    let r = &mut n;
    g[p](array_view_mut(&mut n), || -> Unit { put(r) })
}
