// corpus.md §5.W.4 R-buf-swap-unestablished ❌ R-EntryFact
// `buf_swap` requires both indices below `v.len` (decision 828): `i < v.len` alone does not entail `j < v.len`; run unchecked, the fact monitor stops the call.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::swap as buf_swap};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](0usize);
    buf_push<Int>[a](&mut v, 1);
    if 0usize < v.len { buf_swap<Int>(&mut v, 0usize, 1usize) } else { () };
    destroy[f] v;
    0
}
//| fn main() -> Int with Alloc, Free {
//|     let v: Buf<Int> = Buf::new();
//|     v.push(1);
//|     if 0usize < v.len { v.swap(0usize, 1usize) };
//|     0
//| }
