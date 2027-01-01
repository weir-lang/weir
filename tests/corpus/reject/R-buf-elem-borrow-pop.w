// corpus.md §5.W.4 R-buf-elem-borrow-pop ❌ R-Escape: an element borrow used after `buf_pop` moved that element out
// `buf_pop` writes `v.len`, which with `data` and `cap` says which slots are live: a write to a raw-holding struct's field changes its shape, so `buf_pop` changes a shape behind `v` and the call retires `x`; run unchecked, the pop moves the box out, destroying it frees the `P`, and `x.n` reads a slot no longer initialised.
//~ ERROR R-Escape @13
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_ref_checked as buf_ref_checked};
struct P: forget { n: Int }
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Box[_] P>[a](1usize);
    buf_push<Box[_] P>[a](&mut v, new[a] P { n: 7 });
    let x = buf_ref_checked<Box[_] P>[p](&v, 0usize);
    let o = buf_pop<Box[_] P>(&mut v);
    match o { Some(b) => { destroy b; }, None => {} };
    let r = x.n;
    destroy[f] v;
    r
}
//| let x = &v[0];
//| let last = v.pop();
//| x.n
