// corpus.md §5.W.4 R-buf-struct-lit ❌ R-UnsafeScope
// Building a `Buf` outside `unsafe` could claim initialised slots it does not have: R-UnsafeScope; run unchecked, `buf_get` reads an uninitialised slot.
//~ ERROR R-UnsafeScope @8
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::index as buf_get};
fn main[a: Alloc, f: Free]() -> Int {
    let p = alloc_raw<Int>[a](1usize);
    let v = Buf<Int> { data: p, len: 1usize, cap: 1usize };
    let r = if 0usize < v.len { buf_get<Int>(&v, 0usize) } else { 0 };
    destroy[f] v;
    r
}
