// corpus.md §5.W.4 R-buf-elem-borrow-push ❌ R-Loan: an element borrow used after `buf_push` may have moved the storage
// `buf_push`'s `&mut v` retires `v`'s shape node, so `e` from `first(&v)` is dead; run unchecked, the push reallocated and `*e` reads freed storage.
//~ ERROR R-Loan @15
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
fn first(v: &Buf<Int>) -> &{v} Int requires 0 < v.len {
    buf_ref<Int>(v, 0usize)
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 10);
    let r = if 0usize < v.len {
        let e = first(&v);
        buf_push<Int>[a](&mut v, 20);
        *e
    } else { 0 };
    destroy[f] v;
    r
}
