// corpus.md §5.W.10 A-slice-views-held-by-budget ✅ R-Disjoint: two calls each hand a buffer of views and a disjoint view of one buffer
// Each call stores its view into `b`, a `Buf` of `&mut` views, so `b` comes to depend on element range `0..1`; a borrow keeps that range as its frontier, so the second call's view `1..2` meets nothing `&mut b` reaches. Handing `0..1` twice is R-Loan.
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut_checked as buf_slice_mut_checked};
fn use_it<r: region>[al: Alloc](b: &mut Buf<&mut Slice[r] Int>, out: &mut Slice[r] Int) -> Unit { buf_push<&mut Slice[r] Int>[al](b, out) }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let out = buf_with_capacity<Int>[al](2usize);
    buf_push<Int>[al](&mut out, 0);
    buf_push<Int>[al](&mut out, 0);
    let b = buf_with_capacity<&mut Slice[_] Int>[al](2usize);
    use_it[al](&mut b, buf_slice_mut_checked<Int>[pn](&mut out, 0usize, 1usize));
    use_it[al](&mut b, buf_slice_mut_checked<Int>[pn](&mut out, 1usize, 2usize));
    destroy[fr] b;
    destroy[fr] out;
    0
}
