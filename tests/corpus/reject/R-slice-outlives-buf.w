// corpus.md §5.W.9 R-slice-outlives-buf ❌ R-Escape: a view read after its `Buf` is destroyed
// The view depends on `v`; run unchecked, the read finds freed storage.
//~ ERROR R-Escape @13
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice as buf_slice};
use std::slice::{index as slice_get};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 1);
    if 1usize <= v.len {
        let s = buf_slice<Int>(&v, 0usize, 1usize);
        destroy[f] v;
        if 0usize < s.len { slice_get<Int>(s, 0usize) } else { 0 }
    } else { destroy[f] v; 0 }
}
