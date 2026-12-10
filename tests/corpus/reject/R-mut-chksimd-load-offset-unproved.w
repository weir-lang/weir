// corpus.md §5.K.194 R-mut-chksimd-load-offset-unproved ❌ R-EntryFact: `simd_load` of four lanes at 1 under `4 <= w.len` alone: the bound is `i + 4 <= s.len`, not `4 <= s.len` (decision 3886)
// Decision 3886's survivor deleting `path` from the bound's left `FactTerm` in `simd_result`: the load's bound counts its start `i`; under the mutant it was `4 <= s.len`, which the guard proves, and the load at 1 of a four-element view was accepted.
//~ ERROR R-EntryFact @11
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free]() -> Int {
    let b = buf_with_capacity<i32>[a](4usize);
    let k = 0;
    loop { if k < 4 { buf_push<i32>[a](&mut b, 1i32); k = k +% 1 } else { break } };
    let r = if 4usize <= b.len {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 4usize);
        if 4usize <= w.len { from<i32, Int>(simd_reduce_add(simd_load<Simd[4] i32>(&*w, 1usize))) } else { 0 }
    } else { 0 };
    destroy[f] b;
    r
}
