// corpus.md §5.K.194 R-mut-chksimd-store-shared-view ❌ W-Type: `simd_store` through a shared `&Slice` view, whose bound `4 <= s.len` is proved: a store takes an `&mut Slice` view (decision 3886)
// Decision 3886's survivor `!writes || m.is_mut()` → `true` in `simd_result`: a load reads through either view, a store writes only through `&mut`; under the mutant the shared view's store was accepted. Static only (systems.md §18.2).
//~ ERROR W-Type @6
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn put(s: &Slice[_] i32, v: Simd[4] i32) -> Unit {
    if 4usize <= s.len { simd_store(s, 0usize, v) } else { () }
}
fn main[a: Alloc, f: Free]() -> Int {
    let b = buf_with_capacity<i32>[a](4usize);
    let k = 0;
    loop { if k < 4 { buf_push<i32>[a](&mut b, 1i32); k = k +% 1 } else { break } };
    if 4usize <= b.len {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 4usize);
        put(&*w, simd_splat<Simd[4] i32>(2i32))
    } else { () };
    destroy[f] b;
    0
}
