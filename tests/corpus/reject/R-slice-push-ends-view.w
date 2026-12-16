// corpus.md §5.W.9 R-slice-push-ends-view ❌ R-Escape: a view read after a push that may move the storage
// A view depends on the buffer's shape (R-ShapeStable clause 7), which `buf_push` retires; run unchecked, the push reallocates and the read finds freed storage.
//~ ERROR R-Escape @14
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice as buf_slice};
use std::slice::{index as slice_get};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    let r = if 2usize <= v.len {
        let s = buf_slice<Int>(&v, 0usize, 2usize);
        buf_push<Int>[a](&mut v, 3);
        if 0usize < s.len { slice_get<Int>(s, 0usize) } else { 0 }
    } else { 0 };
    destroy[f] v;
    r
}
