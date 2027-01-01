// corpus.md §5.W.5 R-buf-elem-borrow-pop-helper ❌ R-Escape: an element borrow used after a helper whose footprint is `{len}`
// `shrink`'s summary writes `{len}` through `v` (its callee `buf_pop`'s footprint), a field of the `Buf`'s shape, so the call retires `x`; run unchecked, slot 0 was moved out.
//~ ERROR R-Escape @15
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_ref_checked as buf_ref_checked};
struct P: forget { n: Int }
fn shrink(v: &mut Buf<P>) -> Unit {
    let o = buf_pop<P>(v);
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<P>[a](1usize);
    buf_push<P>[a](&mut v, P { n: 7 });
    let x = buf_ref_checked<P>[p](&v, 0usize);
    shrink(&mut v);
    let r = x.n;
    destroy[f] v;
    r
}
