// corpus.md §5.S.6 R-noalias-view-cover-ends ❌ R-Loan: a subview of `Buf` records handed beside a closure writing a record pushed after an earlier view's call ended (decision 10586)
// `look`'s view computes what slots 0 and 1 hold in place (`Na::covers`); the cover ends with that call (`Na::unfoot`), so the pop and push after it, which no live footprint watches, leave no stale share. Unchecked, `f()` writes `x` of the new record in slot 1 through `wr`'s `q`, and `g` reads it through `s`: `noalias` on `s`. A cover kept past its last view would still hold the popped record there.
//~ ERROR R-Loan @27
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::get_mut_checked as buf_mut, Buf::slice_mut_checked as buf_slice_mut};
use std::slice::{get_ref_checked as elem_ref};
struct P: forget copy { x: Int, y: Int }
fn wr(q: &mut P) -> Unit { q.x = 2 }
fn look[p: Panic](s: &mut Slice[_] P) -> Int {
    let e = elem_ref<P>[p](&*s, 1usize);
    e.x
}
fn g[p: Panic](s: &mut Slice[_] P, f: fn() -> Unit) -> Int {
    f();
    let d = elem_ref<P>[p](&*s, 0usize);
    d.x
}
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<P>[al](2usize);
    buf_push<P>[al](&mut v, P { x: 0, y: 0 });
    buf_push<P>[al](&mut v, P { x: 1, y: 1 });
    let a = look[p](buf_slice_mut<P>[p](&mut v, 0usize, 2usize));
    let old = buf_pop<P>(&mut v);
    buf_push<P>[al](&mut v, P { x: 3, y: 3 });
    let b = buf_mut<P>[p](&mut v, 1usize);
    let s = buf_slice_mut<P>[p](&mut v, 1usize, 2usize);
    let r = g[p](s, || -> Unit { wr(b) });
    destroy[al] v;
    a +% r
}
