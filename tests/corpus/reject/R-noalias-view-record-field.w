// corpus.md §5.S.6 R-noalias-view-record-field ❌ R-Loan: a view of `Buf` records handed beside a closure writing a field of one record through an earlier `&mut` of it (decision 10586)
// `g`'s `s` is a view (`Slot::RawSlice`), a footprint's stretch; a field of the record its slot 0 holds in place is held through the slot's share (`Na::held`), not as a location of the view. Unchecked, `g` reads `x` through `s`, `f()` writes it through `wr`'s `q`, and `g` reads it again through `s`: `noalias` on `s`. A stretch whose shares were lost would see no field of a record.
//~ ERROR R-Loan @21
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut, Buf::slice_mut_checked as buf_slice_mut};
use std::slice::{index_ref_checked as elem_ref};
struct P: forget copy { x: Int, y: Int }
fn wr(q: &mut P) -> Unit { q.x = 2 }
fn g[p: Panic](s: &mut Slice P, f: fn() -> Unit) -> Int {
    let e = elem_ref<P>[p](&*s, 0usize);
    let a = e.x;
    f();
    let d = elem_ref<P>[p](&*s, 0usize);
    a +% d.x
}
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<P>[al](1usize);
    buf_push<P>[al](&mut v, P { x: 0, y: 0 });
    let b = buf_mut<P>[p](&mut v, 0usize);
    let s = buf_slice_mut<P>[p](&mut v, 0usize, 1usize);
    let r = g[p](s, || -> Unit { wr(b) });
    destroy[al] v;
    r
}
