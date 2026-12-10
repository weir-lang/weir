// Vector panic sites natively (`simd.rs`), one `coin()` each: `mul[p]` and `sub[p]` with one
// lane overflowing, `shl[p]` and `shr[p]` with one amount out of range (64, and -1), and a
// `[p]` store whose two lanes overrun the view by one; with every coin false, the value.
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn sum(v: Simd[4] i64) -> Int { from<i64, Int>(simd_reduce_add(v)) }
fn traps[p: Panic](a: Simd[4] i64, k: Simd[4] i64) -> Int {
    let big = simd_with_lane(a, 2usize, 3037000500i64);
    let x = sum(mul[p](a, a)) +% if coin() { sum(mul[p](big, big)) } else { 1 };
    let low = simd_with_lane(a, 1usize, sat<Int, i64>(0 -% 9223372036854775807));
    let y = sum(sub[p](k, a)) +% if coin() { sum(sub[p](low, k)) } else { 2 };
    let far = simd_with_lane(k, 1usize, 64i64);
    let z = sum(shl[p](a, k)) +% if coin() { sum(shl[p](a, far)) } else { 3 };
    let neg = simd_with_lane(k, 3usize, sat<Int, i64>(0 -% 1));
    let w = sum(shr[p](a, simd_reverse(k))) +% if coin() { sum(shr[p](a, neg)) } else { 4 };
    x +% y *% 10 +% z *% 100 +% w *% 1000
}
fn put[p: Panic](s: &mut Slice[_] i64, i: usize, v: Simd[2] i64) -> Unit {
    simd_store[p](s, i, v);
}
fn main[al: Alloc, f: Free, p: Panic]() -> Int {
    let a = simd_with_lane(simd_splat<Simd[4] i64>(7i64), 2usize, 1000i64);
    let k = simd_with_lane(simd_splat<Simd[4] i64>(1i64), 1usize, 63i64);
    let r = traps[p](a, k);
    let b = buf_with_capacity<i64>[al](4usize);
    buf_push<i64>[al](&mut b, 1i64);
    buf_push<i64>[al](&mut b, 2i64);
    buf_push<i64>[al](&mut b, 3i64);
    let at = if coin() { 2usize } else { 1usize };
    let t = if 3usize <= b.len {
        let w = buf_slice_mut<i64>(&mut b, 0usize, 3usize);
        put[p](&mut *w, at, simd_splat<Simd[2] i64>(9i64));
        let v = simd_load<Simd[2] i64>[p](&*w, 1usize);
        from<i64, Int>(simd_lane(v, 0usize)) *% 10 +% from<i64, Int>(simd_lane(v, 1usize))
    } else { 0 };
    destroy[f] b;
    r +% t *% 100000
}
