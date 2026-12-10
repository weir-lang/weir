// corpus.md §5.S.6 R-noalias-subview-neighbour-record ❌ R-Loan: a subview and a view of the whole `Buf` handed together, the subview read past its end beside a closure writing that record (decision 10586)
// `s` is slots `0..1`, `t` slots `0..2`, whose cover computes what slot 1 holds in place too (`Na::covers`); a stretch holds only the records of its own slots (`Na::holds`). Unchecked, `g` reads the record of slot 1 through `s`'s pointer and `f()` writes its `x`: no location of `s`'s referent, so no `noalias` on `s`, and `t` took no part in either access.
//~ ERROR R-Loan @22
//~ UNCHECKED outcome
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::get_mut_checked as buf_mut, Buf::slice_checked as buf_slice, Buf::slice_mut_checked as buf_slice_mut};
struct P: forget copy { x: Int, y: Int }
fn wr(q: &mut P) -> Unit { q.x = 2 }
fn g(t: &Slice[_] P, s: &mut Slice[_] P, f: fn() -> Unit) -> Int {
    let n = t.len;
    let a = unsafe { ptr_read(ptr_offset(slice_ptr(&*s), 1usize)) };
    f();
    let b = unsafe { ptr_read(ptr_offset(slice_ptr(&*s), 1usize)) };
    a.x +% b.x
}
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<P>[al](2usize);
    buf_push<P>[al](&mut v, P { x: 0, y: 0 });
    buf_push<P>[al](&mut v, P { x: 1, y: 1 });
    let b = buf_mut<P>[p](&mut v, 1usize);
    let s = buf_slice_mut<P>[p](&mut v, 0usize, 1usize);
    let t = buf_slice<P>[p](&v, 0usize, 2usize);
    let r = g(t, s, || -> Unit { wr(b) });
    destroy[al] v;
    r
}
