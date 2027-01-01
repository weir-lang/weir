// corpus.md §5.S.6 R-noalias-store-whole-raw ❌ R-Loan: an `&mut` of a field of a `Buf` element handed beside a closure storing a new struct over the element (decision 7975)
// As R-noalias-store-whole-cell, the store into a raw slot (`Slot::Raw`), made by `wrp` through its parameter: unchecked, `f()` stores a new `P` in the element and writes its `v`, and `g` reads it through `a`: `noalias`.
//~ ERROR R-Loan @14
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut, Buf::slice_mut_checked as buf_slice_mut};
struct P: forget { v: Int, w: Int }
fn wrp(x: &mut P) -> Unit { *x = P { v: 2, w: 2 }; (*x).v = 3 }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { f(); *a }
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<P>[al](1usize);
    buf_push<P>[al](&mut v, P { v: 0, w: 0 });
    let b = buf_mut<P>[p](&mut v, 0usize);
    let a = &mut (*b).v;
    let r = g(a, || -> Unit { wrp(b) });
    destroy[al] v;
    r
}
