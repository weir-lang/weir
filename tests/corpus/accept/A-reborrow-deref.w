// corpus.md §5.W.4 A-reborrow-deref ✅ W-Type: `&*v` reborrows what an `&mut` parameter points to as a shared borrow, here to read a `Buf` element
// The reborrow's origins are the parameter's referent; `v.len` read through it is the same fact term.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn first(v: &mut Buf<Int>) -> Int {
    if 0usize < v.len { buf_get<Int>(&*v, 0usize) } else { 0 }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 7);
    let r = first(&mut v);
    destroy[f] v;
    r
}
