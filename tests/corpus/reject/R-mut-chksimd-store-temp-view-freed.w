// corpus.md §5.K.194 R-mut-chksimd-store-temp-view-freed ❌ R-Escape: `simd_store` into a temporary view of `b` whose index operand destroys `b`; unchecked, the store writes freed storage (decision 3887)
// Decision 3887's hole, for a store and a view no local holds: only the held operand depends on `b`.
//~ ERROR R-Escape @10
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let b = buf_with_capacity<i32>[a](1usize);
    buf_push<i32>[a](&mut b, 1i32);
    if 1usize <= b.len {
        simd_store[p](buf_slice_mut<i32>(&mut b, 0usize, 1usize), { destroy[f] b; 0usize }, simd_splat<Simd[1] i32>(3i32));
        0
    } else { destroy[f] b; 0 }
}
