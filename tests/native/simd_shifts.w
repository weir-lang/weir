// Vector shifts by one scalar amount natively (`simd.rs`, decision 7424): `shl_proved` and
// `shr_proved` under a dominating bound and `shl[p]`/`shr[p]` at every lane width, signed `>>`
// arithmetic and unsigned logical, with amounts a `coin()` chooses, which -O2 cannot fold;
// `shr[p]` traps on an amount past the width and on a negative one. `hi` is the classifier's
// nibble shift, measured whole by `vector_shift_by_scalar_is_one_shift`.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }

fn hi(v: Simd[32] u8) -> Simd[32] u8 { shr_proved(v, 4u8) }

fn u8s[p: Panic](v: Simd[16] u8, k: u8) -> Int {
    let a = if 0u8 <= k { if k < 8u8 { shr_proved(v, k) } else { v } } else { v };
    let acc = mix(0, from<u8, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, from<u8, Int>(simd_reduce_add(shl[p](v, k))));
    mix(acc, from<u8, Int>(simd_reduce_xor(shr_proved(shl_proved(v, 7u8), 0u8))))
}

fn i8s[p: Panic](v: Simd[32] i8, k: i8) -> Int {
    let a = if 0i8 <= k { if k < 8i8 { shl_proved(v, k) } else { v } } else { v };
    let acc = mix(0, from<i8, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, from<i8, Int>(simd_reduce_add(shr[p](v, k))));
    mix(acc, from<i8, Int>(simd_reduce_xor(shr_proved(v, 7i8))))
}

fn u16s[p: Panic](v: Simd[8] u16, k: u16) -> Int {
    let a = if 0u16 <= k { if k < 16u16 { shr_proved(v, k) } else { v } } else { v };
    let acc = mix(0, from<u16, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, from<u16, Int>(simd_reduce_add(shl[p](v, k))));
    mix(acc, from<u16, Int>(simd_reduce_xor(shr_proved(v, 15u16))))
}

fn i16s[p: Panic](v: Simd[16] i16, k: i16) -> Int {
    let a = if 0i16 <= k { if k < 16i16 { shr_proved(v, k) } else { v } } else { v };
    let acc = mix(0, from<i16, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, from<i16, Int>(simd_reduce_add(shl[p](v, k))));
    mix(acc, from<i16, Int>(simd_reduce_xor(shr_proved(v, 15i16))))
}

fn u32s[p: Panic](v: Simd[8] u32, k: u32) -> Int {
    let a = if 0u32 <= k { if k < 32u32 { shl_proved(v, k) } else { v } } else { v };
    let acc = mix(0, from<u32, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, from<u32, Int>(simd_reduce_add(shr[p](v, k))));
    mix(acc, from<u32, Int>(simd_reduce_xor(shr_proved(v, 31u32))))
}

fn i32s[p: Panic](v: Simd[4] i32, k: i32) -> Int {
    let a = if 0i32 <= k { if k < 32i32 { shr_proved(v, k) } else { v } } else { v };
    let acc = mix(0, from<i32, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, from<i32, Int>(simd_reduce_add(shl[p](v, k))));
    mix(acc, from<i32, Int>(simd_reduce_xor(shr_proved(v, 31i32))))
}

fn u64s[p: Panic](v: Simd[2] u64, k: u64) -> Int {
    let a = if 0u64 <= k { if k < 64u64 { shr_proved(v, k) } else { v } } else { v };
    let acc = mix(0, wrap<u64, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, wrap<u64, Int>(simd_reduce_add(shl[p](v, k))));
    mix(acc, wrap<u64, Int>(simd_reduce_xor(shr_proved(v, 63u64))))
}

fn i64s[p: Panic](v: Simd[8] i64, k: i64) -> Int {
    let a = if 0i64 <= k { if k < 64i64 { shr_proved(v, k) } else { v } } else { v };
    let acc = mix(0, from<i64, Int>(simd_reduce_xor(a)));
    let acc = mix(acc, from<i64, Int>(simd_reduce_add(shl[p](v, k))));
    mix(acc, from<i64, Int>(simd_reduce_xor(shr_proved(v, 63i64))))
}

fn main[p: Panic]() -> Int {
    let s = if coin() { 3 } else { 0 };
    let n = if coin() { 1 } else { 0 };
    let acc = mix(0, from<u8, Int>(simd_reduce_xor(hi(simd_splat<Simd[32] u8>(sat<Int, u8>(167 +% s))))));
    let acc = mix(acc, u8s[p](simd_with_lane(simd_splat<Simd[16] u8>(200u8), 3usize, 1u8), sat<Int, u8>(s +% 4)));
    let acc = mix(acc, i8s[p](simd_with_lane(simd_splat<Simd[32] i8>(sat<Int, i8>(0 -% 128)), 5usize, 127i8), sat<Int, i8>(s +% 4)));
    let acc = mix(acc, u16s[p](simd_with_lane(simd_splat<Simd[8] u16>(40000u16), 1usize, 3u16), sat<Int, u16>(s +% 12)));
    let acc = mix(acc, i16s[p](simd_with_lane(simd_splat<Simd[16] i16>(sat<Int, i16>(0 -% 30000)), 9usize, 7i16), sat<Int, i16>(s +% 12)));
    let acc = mix(acc, u32s[p](simd_with_lane(simd_splat<Simd[8] u32>(4000000000u32), 2usize, 5u32), sat<Int, u32>(s +% 28)));
    let acc = mix(acc, i32s[p](simd_with_lane(simd_splat<Simd[4] i32>(sat<Int, i32>(0 -% 2000000000)), 0usize, 9i32), sat<Int, i32>(s +% 28)));
    let acc = mix(acc, u64s[p](simd_with_lane(simd_splat<Simd[2] u64>(18000000000000000000u64), 1usize, 6u64), sat<Int, u64>(s +% 60)));
    let acc = mix(acc, i64s[p](simd_with_lane(simd_splat<Simd[8] i64>(sat<Int, i64>(0 -% 9000000000000000000)), 4usize, 11i64), sat<Int, i64>(s +% 60)));
    // The traps: an amount of 8 on `u8` lanes, then -1 on `i32` ones.
    let far = sat<Int, u8>(5 +% s);
    let x = if coin() { from<u8, Int>(simd_reduce_add(shr[p](simd_splat<Simd[16] u8>(9u8), far))) } else { 0 };
    let neg = sat<Int, i32>(0 -% n);
    let y = if coin() { from<i32, Int>(simd_reduce_add(shl[p](simd_splat<Simd[4] i32>(9i32), neg))) } else { 0 };
    mix(acc, x +% y)
}
