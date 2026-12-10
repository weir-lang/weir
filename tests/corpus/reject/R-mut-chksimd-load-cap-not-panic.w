// corpus.md §5.K.194 R-mut-chksimd-load-cap-not-panic ❌ W-Cap: `simd_load[a]` names an `Alloc` capability where a panicking load takes a `Panic` one (decision 3886)
// Decision 3886's survivor `!caps.is_empty()` → `false` in `check_simd_op`'s guard: a load or store naming a capability resolves it as its `Panic`; under the mutant the capability was never resolved, so the `Alloc` passed. Static only (systems.md §18.2).
//~ ERROR W-Cap @10
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free]() -> Int {
    let b = buf_with_capacity<i32>[a](4usize);
    buf_push<i32>[a](&mut b, 1i32);
    let r = if 1usize <= b.len {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 1usize);
        from<i32, Int>(simd_reduce_add(simd_load<Simd[4] i32>[a](&*w, 0usize)))
    } else { 0 };
    destroy[f] b;
    r
}
