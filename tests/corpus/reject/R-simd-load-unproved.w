// corpus.md §5.W.22 R-simd-load-unproved ❌ R-EntryFact: `simd_load` of four lanes at 0 from a view whose length no fact bounds
//~ ERROR R-EntryFact @9
// Static only (systems.md §18, design decision 71).
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free]() -> Int {
    let b = buf_with_capacity<i32>[a](4usize);
    let r = {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 0usize);
        from<i32, Int>(simd_reduce_add(simd_load<Simd[4] i32>(&*w, 0usize)))
    };
    destroy[f] b;
    r
}
