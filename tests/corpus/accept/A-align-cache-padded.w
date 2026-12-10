// corpus.md §5.W.23 A-align-cache-padded ✅ W-Align: a `Buf` of four `std::cell::CachePadded<Atomic[u64]>` puts its elements 128 bytes apart, each 128-aligned: `CachePadded` is `(128, 128)` and every element's address has `ptr_align_offset(e, 128) == 0`; each counter is reached through `get` (decision 3878)
// `layout_of` coded as `4 * size + align` is 640; each element adds `fetch_add`'s previous value (its index) after adding 10, then reads back `10 + i`, and a misaligned element would add 1000000. Value 640 + (0 + 1 + 2 + 3) + (10 + 11 + 12 + 13) = 692.
//~ OUTCOME value 692
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_checked as buf_slice_checked};
use std::cell::{CachePadded, CachePadded::new as cp_new, CachePadded::get as cp_get};
fn main[al: Alloc, p: Panic]() -> u64 {
    let v = buf_with_capacity<CachePadded<Atomic[u64]>>[al](4usize);
    for i in 0..4 { buf_push<CachePadded<Atomic[u64]>>[al](&mut v, cp_new<Atomic[u64]>(atomic(wrap<Int, u64>(i)))) };
    let s = buf_slice_checked<CachePadded<Atomic[u64]>>[p](&v, 0usize, 4usize);
    let q = slice_ptr(s);
    let acc = unsafe { wrap<usize, u64>(layout_of<CachePadded<Atomic[u64]>>().size *% 4usize +% layout_of<CachePadded<Atomic[u64]>>().align) };
    for i in 0..4 {
        let e = ptr_offset(q, wrap<Int, usize>(i));
        let off = if ptr_align_offset(e, 128usize) == 0usize { 0u64 } else { 1000000u64 };
        let c = unsafe { cp_get<Atomic[u64]>(ptr_ref(e)) };
        let old = fetch_add(c, 10u64, SeqCst);
        acc = acc +% off +% old +% atomic_load(c, SeqCst)
    };
    destroy[al] v;
    acc
}
