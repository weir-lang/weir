// corpus.md §5.W.4 R-buf-insert-past-len ❌ R-EntryFact
// `buf_insert` requires `i <= v.len` (decision 828): inserting at `v.len + 1` would leave an uninitialised slot below `len`; run unchecked, the fact monitor stops the call.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::insert as buf_insert};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](0usize);
    let i = v.len +% 1usize;
    buf_insert<Int>[a](&mut v, i, 7);
    destroy[f] v;
    0
}
//| fn main() -> Int with Alloc, Free {
//|     let v: Buf<Int> = Buf::new();
//|     let i = v.len +% 1usize;
//|     v.insert(i, 7);
//|     0
//| }
