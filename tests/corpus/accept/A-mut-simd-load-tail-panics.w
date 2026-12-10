// corpus.md §5.K.194 A-mut-simd-load-tail-panics ✅ R-PanicSite: a `[p]` load of two lanes at index 1 of a two-element view panics: the view holds two lanes but `1 > 2 - 2` (decision 3886)
// Kills `simd_op`'s mutants replacing the bound `len - n` with `len + n` or `len / n`: both admit index 1 and read past the view.
//~ OUTCOME halt "vector out of bounds"
//~ TRACE fatal:vector out of bounds
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let b = buf_with_capacity<i32>[a](2usize);
    buf_push<i32>[a](&mut b, 1i32);
    buf_push<i32>[a](&mut b, 2i32);
    let r = if 2usize <= b.len {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 2usize);
        let v = simd_load<Simd[2] i32>[p](&*w, 1usize);
        from<i32, Int>(simd_reduce_add(v))
    } else { 0 };
    destroy[f] b;
    r
}
