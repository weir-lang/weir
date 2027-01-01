// corpus.md §5.W.5 A-footprint-buf-replace ✅ R-Footprint: `buf_replace` writes no field of the `Buf`
// `buf_replace` writes element storage only, one slot: its footprint is `{[i]}` (R-Footprint clauses 6, 8). The fact `1 < v.len` survives it, and so does the element borrow `e`: its range `[0, 1)` lies apart from the slot `[1, 2)` the call writes.
//~ OUTCOME value 37
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_ref as buf_ref, Buf::replace_at as buf_replace};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 10);
    buf_push<Int>[a](&mut v, 20);
    let r = if 1usize < v.len {
        let e = buf_ref<Int>(&v, 0usize);
        let old = buf_replace<Int>(&mut v, 1usize, 7);
        *e +% old +% buf_get<Int>(&v, 1usize)
    } else { 0 };
    destroy[f] v;
    r
}
