// corpus.md §5.W.4 R-buf-field-write ❌ R-UnsafeScope
// A `Buf`'s fields carry `len <= cap`: safe code writing `v.len` is R-UnsafeScope; run unchecked, `buf_get` then reads past the allocation.
//~ ERROR R-UnsafeScope @9
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 10);
    v.len = 100usize;
    let r = if 50usize < v.len { buf_get<Int>(&v, 50usize) } else { 0 };
    destroy[f] v;
    r
}
