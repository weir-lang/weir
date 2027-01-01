// corpus.md §5.W.4 R-buf-get-unproved ❌ R-EntryFact
// `buf_get` requires `i < v.len`: nothing establishes `1 < v.len` with one element pushed.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 10);
    let r = buf_get<Int>(&v, 1usize);
    destroy[f] v;
    r
}
