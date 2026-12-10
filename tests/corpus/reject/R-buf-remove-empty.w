// corpus.md §5.W.4 R-buf-remove-empty ❌ R-EntryFact
// `buf_remove` and `buf_swap_remove` require `i < v.len` (decision 828): on an empty `Buf` they would move an uninitialised slot out; run unchecked, the fact monitor stops the first.
//~ ERROR R-EntryFact @9
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::remove as buf_remove, Buf::swap_remove as buf_swap_remove};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](0usize);
    let x = buf_remove<Int>(&mut v, 0usize);
    let y = buf_swap_remove<Int>(&mut v, 0usize);
    destroy[f] v;
    x +% y
}
//| fn main() -> Int with Alloc, Free {
//|     let v: Buf<Int> = Buf::new();
//|     let x = v.remove(0usize);
//|     let y = v.swap_remove(0usize);
//|     x +% y
//| }
