// corpus.md §5.W.22 A-simd-load-store-proved ✅ R-EntryFact: `simd_load` and `simd_store` of four lanes at `i` are proved by `i <= out.len - 4` with no check, and a `[p]` load panics only where it does not fit
// `double4` doubles lanes 2..6 of `0, 1, …, 7` in place; `sum8` loads all eight through its `Panic` and sums them: `28 + 2 + 3 + 4 + 5`. Value 42 (systems.md §18.2, design decision 71).
//~ OUTCOME value 42
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn double4(out: &mut Slice[_] i32, i: usize) -> Unit {
    if 4usize <= out.len {
        if i <= sub_proved(out.len, 4usize) {
            let v = simd_load<Simd[4] i32>(&*out, i);
            simd_store(&mut *out, i, v +% v);
        } else { () }
    } else { () }
}
fn sum8[p: Panic](s: &Slice[_] i32) -> Int {
    let v = simd_load<Simd[8] i32>[p](s, 0usize);
    from<i32, Int>(simd_reduce_add(v))
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let b = buf_with_capacity<i32>[a](8usize);
    let k = 0;
    loop { if k < 8 { buf_push<i32>[a](&mut b, sat<Int, i32>(k)); k = k +% 1 } else { break } };
    let r = if 8usize <= b.len {
        double4(buf_slice_mut<i32>(&mut b, 0usize, 8usize), 2usize);
        let w = buf_slice_mut<i32>(&mut b, 0usize, 8usize);
        sum8[p](&*w)
    } else { 0 };
    destroy[f] b;
    r
}
