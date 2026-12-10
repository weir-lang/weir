// A 16-byte tag-group probe (`simd.rs`): the lanes of `s[i .. i + 16]` equal to `h`, as bits.
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn probe(s: &Slice[_] u8, i: usize, h: u8) -> u64 {
    if 16usize <= s.len {
        if i <= sub_proved(s.len, 16usize) {
            mask_bits(simd_eq(simd_load<Simd[16] u8>(s, i), simd_splat<Simd[16] u8>(h)))
        } else { 0u64 }
    } else { 0u64 }
}
fn main[a: Alloc, f: Free]() -> u64 {
    let b = buf_with_capacity<u8>[a](32usize);
    let k = 0;
    loop { if k < 32 { buf_push<u8>[a](&mut b, sat<Int, u8>(k)); k = k +% 1 } else { break } };
    let r = if 32usize <= b.len {
        let w = buf_slice_mut<u8>(&mut b, 0usize, 32usize);
        probe(&*w, 3usize, 5u8)
    } else { 0u64 };
    destroy[f] b;
    r
}
