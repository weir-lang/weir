// corpus.md §5.W.4 A-buf-elem-borrow ✅ R-ShapeStable: element borrows from `buf_mut` and `buf_ref`, the latter through a helper declared `-> &{v} Int`
// An element borrow depends on the buffer's shape node, which a declared result origin carries across `first` and `buf_ref` to the caller; reads of the buffer keep it, and `buf_mut`'s `&mut v` cannot keep the borrow past the call, so `v.len` facts survive it.
//~ OUTCOME value 20
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_ref as buf_ref, Buf::index_mut as buf_mut};
fn first(v: &Buf<Int>) -> &{v} Int requires 0 < v.len {
    buf_ref<Int>(v, 0usize)
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 10);
    buf_push<Int>[a](&mut v, 20);
    let r = if 1usize < v.len {
        let m = buf_mut<Int>(&mut v, 1usize);
        *m = 25;
        if 0usize < v.len {
            let e = first(&v);
            *e +% buf_get<Int>(&v, 0usize)
        } else { 0 }
    } else { 0 };
    destroy[f] v;
    r
}
