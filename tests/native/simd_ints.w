// Integer lanes natively (`simd.rs`): signed and unsigned comparisons, every reduction, masks
// queried, selected through and returned, wrapping, saturating, bitwise and in-range `[p]`
// arithmetic and shifts at 8-, 16-, 32- and 64-bit lanes, from a `coin()`-chosen value -O2
// cannot fold.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn b(x: Bool) -> Int { if x { 1 } else { 0 } }
fn first(o: Option<usize>) -> Int { match o { Some(k) => sat<usize, Int>(k), None => 0 -% 1 } }
fn m8(m: Mask[8] i8) -> Int { sat<u64, Int>(mask_bits(m)) }
fn mu(m: Mask[8] u8) -> Int { sat<u64, Int>(mask_bits(m)) }
fn signed(s: Int) -> Int {
    let a = simd_splat<Simd[8] i8>(sat<Int, i8>(s));
    let a = simd_with_lane(a, 1usize, sat<Int, i8>(0 -% 128));
    let a = simd_with_lane(a, 2usize, 127i8);
    let a = simd_with_lane(a, 3usize, 0i8);
    let a = simd_with_lane(a, 5usize, sat<Int, i8>(s *% 3));
    let a = simd_with_lane(a, 6usize, sat<Int, i8>(0 -% 1));
    let r = simd_reverse(a);
    let acc = mix(0, from<i8, Int>(simd_reduce_min(a)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_max(a)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_add(a)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_and(a)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_or(a)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, m8(simd_eq(a, r)));
    let acc = mix(acc, m8(simd_lt(a, r)));
    let acc = mix(acc, m8(simd_le(a, r)));
    let acc = mix(acc, m8(simd_gt(a, r)));
    let acc = mix(acc, m8(simd_ge(a, r)));
    let acc = mix(acc, first(mask_first(simd_lt(a, r))));
    let acc = mix(acc, first(mask_first(simd_gt(a, simd_splat<Simd[8] i8>(127i8)))));
    let acc = mix(acc, b(mask_any(simd_eq(a, simd_splat<Simd[8] i8>(127i8)))));
    let acc = mix(acc, b(mask_all(simd_le(a, simd_splat<Simd[8] i8>(127i8)))));
    let acc = mix(acc, b(mask_all(simd_lt(a, simd_splat<Simd[8] i8>(127i8)))));
    let sel = simd_select(simd_gt(a, r), a, r);
    let acc = mix(acc, from<i8, Int>(simd_lane(sel, 1usize)) +% from<i8, Int>(simd_lane(sel, 6usize)));
    let w = a +% r;
    let acc = mix(acc, from<i8, Int>(simd_lane(w, 2usize)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_add(a -% r)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_xor(a *% r)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_add(saturating_add(a, r))));
    let acc = mix(acc, from<i8, Int>(simd_reduce_xor(saturating_sub(a, r))));
    let acc = mix(acc, from<i8, Int>(simd_reduce_or(saturating_mul(a, r))));
    let acc = mix(acc, from<i8, Int>(simd_reduce_min(saturating_mul(a, r))));
    let acc = mix(acc, from<i8, Int>(simd_reduce_xor(bit_and(a, r))));
    let acc = mix(acc, from<i8, Int>(simd_reduce_xor(bit_or(a, r))));
    let acc = mix(acc, from<i8, Int>(simd_reduce_add(bit_xor(a, r))));
    let acc = mix(acc, from<i8, Int>(simd_reduce_add(bit_not(a))));
    acc
}
fn unsigned[p0: Panic](s: Int) -> Int {
    let a = simd_splat<Simd[8] u8>(sat<Int, u8>(s));
    let a = simd_with_lane(a, 1usize, 255u8);
    let a = simd_with_lane(a, 2usize, 128u8);
    let a = simd_with_lane(a, 3usize, 0u8);
    let a = simd_with_lane(a, 5usize, sat<Int, u8>(s *% 3));
    let r = simd_reverse(a);
    let acc = mix(0, from<u8, Int>(simd_reduce_min(a)));
    let acc = mix(acc, from<u8, Int>(simd_reduce_max(a)));
    let acc = mix(acc, from<u8, Int>(simd_reduce_add(a)));
    let acc = mix(acc, mu(simd_lt(a, r)));
    let acc = mix(acc, mu(simd_ge(a, r)));
    let acc = mix(acc, from<u8, Int>(simd_reduce_add(saturating_add(a, r))));
    let acc = mix(acc, from<u8, Int>(simd_reduce_xor(saturating_sub(a, r))));
    let acc = mix(acc, from<u8, Int>(simd_reduce_or(saturating_mul(a, r))));
    let acc = mix(acc, from<u8, Int>(simd_reduce_max(saturating_mul(a, r))));
    let k = simd_with_lane(simd_splat<Simd[8] u8>(3u8), 0usize, 7u8);
    let acc = mix(acc, from<u8, Int>(simd_reduce_xor(shl[p0](a, k))));
    let acc = mix(acc, from<u8, Int>(simd_reduce_add(shr[p0](a, k))));
    acc
}
fn shifts[p: Panic](s: Int) -> Int {
    let a = simd_with_lane(simd_splat<Simd[4] i32>(sat<Int, i32>(s)), 1usize, sat<Int, i32>(0 -% 1000));
    let k = simd_with_lane(simd_splat<Simd[4] i32>(3i32), 2usize, 31i32);
    let acc = mix(0, from<i32, Int>(simd_reduce_xor(shl[p](a, k))));
    let acc = mix(acc, from<i32, Int>(simd_reduce_add(shr[p](a, k))));
    let acc = mix(acc, from<i32, Int>(simd_reduce_add(add[p](a, k))));
    let acc = mix(acc, from<i32, Int>(simd_reduce_add(sub[p](a, k))));
    let acc = mix(acc, from<i32, Int>(simd_reduce_add(mul[p](a, k))));
    acc
}
fn wide(s: Int) -> Int {
    let a = simd_with_lane(simd_splat<Simd[2] u64>(sat<Int, u64>(s)), 1usize, 18446744073709551615u64);
    let c = simd_with_lane(simd_splat<Simd[4] i64>(sat<Int, i64>(s)), 3usize, sat<Int, i64>(0 -% 9));
    let acc = mix(0, wrap<u64, Int>(simd_reduce_min(a)));
    let acc = mix(acc, wrap<u64, Int>(simd_reduce_max(a)));
    let acc = mix(acc, wrap<u64, Int>(simd_reduce_add(a)));
    let acc = mix(acc, from<i64, Int>(simd_reduce_min(c)));
    let acc = mix(acc, from<i64, Int>(simd_reduce_max(c)));
    let acc = mix(acc, from<i64, Int>(simd_reduce_add(saturating_mul(c, c))));
    let h = simd_with_lane(simd_splat<Simd[16] u16>(sat<Int, u16>(s)), 9usize, 65535u16);
    let acc = mix(acc, from<u16, Int>(simd_reduce_add(h)));
    let acc = mix(acc, sat<u64, Int>(mask_bits(simd_eq(h, simd_splat<Simd[16] u16>(65535u16)))));
    acc
}
fn main[p0: Panic]() -> Int {
    let s = if coin() { 100 } else { 0 -% 7 };
    let acc = mix(signed(s), unsigned[p0](s));
    let acc = mix(acc, shifts[p0](s));
    mix(acc, wide(s))
}
