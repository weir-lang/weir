// corpus.md §5.W.22 A-simd-load-panics ✅ R-PanicSite: a `[p]` load of four lanes from a two-element view panics through `p`, which the root's handler makes a halt
//~ OUTCOME halt "vector out of bounds"
//~ TRACE fatal:vector out of bounds
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let b = buf_with_capacity<i32>[a](2usize);
    buf_push<i32>[a](&mut b, 1i32);
    buf_push<i32>[a](&mut b, 2i32);
    let r = if 2usize <= b.len {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 2usize);
        let v = simd_load<Simd[4] i32>[p](&*w, 0usize);
        from<i32, Int>(simd_reduce_add(v))
    } else { 0 };
    destroy[f] b;
    r
}
