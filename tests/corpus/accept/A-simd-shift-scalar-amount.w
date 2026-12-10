// corpus.md §5.W.22 A-simd-shift-scalar-amount ✅ R-OverflowFact: `shl_proved` and `shr_proved` shift every lane of a `Simd[n] τ` by one amount `k: τ`, accepted where the scalar `shl_proved(x, k)` on a `τ` would be: under facts bounding `k` within `0..bits`, or a literal amount in range; `shl[p]` and `shr[p]` take one amount too, beside one amount per lane
// At every lane width, signed and unsigned, each lane of `v << k`, `v >> k` and `(v << 0) >> (bits - 1)` equals the scalar shift of that lane (`>>` arithmetic on signed lanes, logical on unsigned ones), for `k` = 0, 3 and `bits - 1` bounded by a dominating `if`: 8 widths, 3 amounts, 4 lanes and 3 shifts are 288 checks. Then `200u8 >> 4` is 12 lane by lane by `shr[p]` with one amount, by `shr[p]` with an amount per lane and by `shr_proved` with an unsuffixed literal amount: 291 (decision 7424).
//~ OUTCOME value 291
//~ EVERY value 291
fn one(ok: Bool) -> Int { if ok { 1 } else { 0 } }

fn w_u8(v: Simd[4] u8, k: u8) -> Int {
    if 0u8 <= k { if k < 8u8 {
        let l = shl_proved(v, k);
        let r = shr_proved(v, k);
        let z = shr_proved(shl_proved(v, 0u8), 7);
        let ok = 0;
        let i = 0usize;
        loop {
            if i < 4usize {
                let x = simd_lane(v, i);
                ok = ok +% one(simd_lane(l, i) == shl_proved(x, k)) +% one(simd_lane(r, i) == shr_proved(x, k)) +% one(simd_lane(z, i) == shr_proved(x, 7u8));
                i = i +% 1usize
            } else { break }
        };
        ok
    } else { 0 } } else { 0 }
}

fn w_i8(v: Simd[4] i8, k: i8) -> Int {
    if 0i8 <= k { if k < 8i8 {
        let l = shl_proved(v, k);
        let r = shr_proved(v, k);
        let z = shr_proved(shl_proved(v, 0i8), 7);
        let ok = 0;
        let i = 0usize;
        loop {
            if i < 4usize {
                let x = simd_lane(v, i);
                ok = ok +% one(simd_lane(l, i) == shl_proved(x, k)) +% one(simd_lane(r, i) == shr_proved(x, k)) +% one(simd_lane(z, i) == shr_proved(x, 7i8));
                i = i +% 1usize
            } else { break }
        };
        ok
    } else { 0 } } else { 0 }
}

fn w_u16(v: Simd[4] u16, k: u16) -> Int {
    if 0u16 <= k { if k < 16u16 {
        let l = shl_proved(v, k);
        let r = shr_proved(v, k);
        let z = shr_proved(shl_proved(v, 0u16), 15);
        let ok = 0;
        let i = 0usize;
        loop {
            if i < 4usize {
                let x = simd_lane(v, i);
                ok = ok +% one(simd_lane(l, i) == shl_proved(x, k)) +% one(simd_lane(r, i) == shr_proved(x, k)) +% one(simd_lane(z, i) == shr_proved(x, 15u16));
                i = i +% 1usize
            } else { break }
        };
        ok
    } else { 0 } } else { 0 }
}

fn w_i16(v: Simd[4] i16, k: i16) -> Int {
    if 0i16 <= k { if k < 16i16 {
        let l = shl_proved(v, k);
        let r = shr_proved(v, k);
        let z = shr_proved(shl_proved(v, 0i16), 15);
        let ok = 0;
        let i = 0usize;
        loop {
            if i < 4usize {
                let x = simd_lane(v, i);
                ok = ok +% one(simd_lane(l, i) == shl_proved(x, k)) +% one(simd_lane(r, i) == shr_proved(x, k)) +% one(simd_lane(z, i) == shr_proved(x, 15i16));
                i = i +% 1usize
            } else { break }
        };
        ok
    } else { 0 } } else { 0 }
}

fn w_u32(v: Simd[4] u32, k: u32) -> Int {
    if 0u32 <= k { if k < 32u32 {
        let l = shl_proved(v, k);
        let r = shr_proved(v, k);
        let z = shr_proved(shl_proved(v, 0u32), 31);
        let ok = 0;
        let i = 0usize;
        loop {
            if i < 4usize {
                let x = simd_lane(v, i);
                ok = ok +% one(simd_lane(l, i) == shl_proved(x, k)) +% one(simd_lane(r, i) == shr_proved(x, k)) +% one(simd_lane(z, i) == shr_proved(x, 31u32));
                i = i +% 1usize
            } else { break }
        };
        ok
    } else { 0 } } else { 0 }
}

fn w_i32(v: Simd[4] i32, k: i32) -> Int {
    if 0i32 <= k { if k < 32i32 {
        let l = shl_proved(v, k);
        let r = shr_proved(v, k);
        let z = shr_proved(shl_proved(v, 0i32), 31);
        let ok = 0;
        let i = 0usize;
        loop {
            if i < 4usize {
                let x = simd_lane(v, i);
                ok = ok +% one(simd_lane(l, i) == shl_proved(x, k)) +% one(simd_lane(r, i) == shr_proved(x, k)) +% one(simd_lane(z, i) == shr_proved(x, 31i32));
                i = i +% 1usize
            } else { break }
        };
        ok
    } else { 0 } } else { 0 }
}

fn w_u64(v: Simd[4] u64, k: u64) -> Int {
    if 0u64 <= k { if k < 64u64 {
        let l = shl_proved(v, k);
        let r = shr_proved(v, k);
        let z = shr_proved(shl_proved(v, 0u64), 63);
        let ok = 0;
        let i = 0usize;
        loop {
            if i < 4usize {
                let x = simd_lane(v, i);
                ok = ok +% one(simd_lane(l, i) == shl_proved(x, k)) +% one(simd_lane(r, i) == shr_proved(x, k)) +% one(simd_lane(z, i) == shr_proved(x, 63u64));
                i = i +% 1usize
            } else { break }
        };
        ok
    } else { 0 } } else { 0 }
}

fn w_i64(v: Simd[4] i64, k: i64) -> Int {
    if 0i64 <= k { if k < 64i64 {
        let l = shl_proved(v, k);
        let r = shr_proved(v, k);
        let z = shr_proved(shl_proved(v, 0i64), 63);
        let ok = 0;
        let i = 0usize;
        loop {
            if i < 4usize {
                let x = simd_lane(v, i);
                ok = ok +% one(simd_lane(l, i) == shl_proved(x, k)) +% one(simd_lane(r, i) == shr_proved(x, k)) +% one(simd_lane(z, i) == shr_proved(x, 63i64));
                i = i +% 1usize
            } else { break }
        };
        ok
    } else { 0 } } else { 0 }
}

fn main[p: Panic]() -> Int {
    let n = 0;
    let v = simd_with_lane(simd_with_lane(simd_with_lane(simd_splat<Simd[4] u8>(200u8), 1usize, 1u8), 2usize, 128u8), 3usize, 255u8);
    let n = n +% w_u8(v, 0u8) +% w_u8(v, 3u8) +% w_u8(v, 7u8);
    let v = simd_with_lane(simd_with_lane(simd_with_lane(simd_splat<Simd[4] i8>(sat<Int, i8>(0 -% 128)), 1usize, sat<Int, i8>(0 -% 1)), 2usize, 5i8), 3usize, 127i8);
    let n = n +% w_i8(v, 0i8) +% w_i8(v, 3i8) +% w_i8(v, 7i8);
    let v = simd_with_lane(simd_with_lane(simd_with_lane(simd_splat<Simd[4] u16>(40000u16), 1usize, 1u16), 2usize, 32768u16), 3usize, 65535u16);
    let n = n +% w_u16(v, 0u16) +% w_u16(v, 3u16) +% w_u16(v, 15u16);
    let v = simd_with_lane(simd_with_lane(simd_with_lane(simd_splat<Simd[4] i16>(sat<Int, i16>(0 -% 32768)), 1usize, sat<Int, i16>(0 -% 1)), 2usize, 5i16), 3usize, 32767i16);
    let n = n +% w_i16(v, 0i16) +% w_i16(v, 3i16) +% w_i16(v, 15i16);
    let v = simd_with_lane(simd_with_lane(simd_with_lane(simd_splat<Simd[4] u32>(4000000000u32), 1usize, 1u32), 2usize, 2147483648u32), 3usize, 4294967295u32);
    let n = n +% w_u32(v, 0u32) +% w_u32(v, 3u32) +% w_u32(v, 31u32);
    let v = simd_with_lane(simd_with_lane(simd_with_lane(simd_splat<Simd[4] i32>(sat<Int, i32>(0 -% 2147483648)), 1usize, sat<Int, i32>(0 -% 1)), 2usize, 5i32), 3usize, 2147483647i32);
    let n = n +% w_i32(v, 0i32) +% w_i32(v, 3i32) +% w_i32(v, 31i32);
    let v = simd_with_lane(simd_with_lane(simd_with_lane(simd_splat<Simd[4] u64>(18000000000000000000u64), 1usize, 1u64), 2usize, 9223372036854775808u64), 3usize, 18446744073709551615u64);
    let n = n +% w_u64(v, 0u64) +% w_u64(v, 3u64) +% w_u64(v, 63u64);
    let v = simd_with_lane(simd_with_lane(simd_with_lane(simd_splat<Simd[4] i64>(sat<Int, i64>(0 -% 9223372036854775807)), 1usize, sat<Int, i64>(0 -% 1)), 2usize, 5i64), 3usize, 9223372036854775807i64);
    let n = n +% w_i64(v, 0i64) +% w_i64(v, 3i64) +% w_i64(v, 63i64);
    let u = simd_splat<Simd[4] u8>(200u8);
    let a = shr[p](u, 4u8);
    let b = shr[p](u, simd_splat<Simd[4] u8>(4u8));
    let c = shr_proved(u, 4);
    n +% one(simd_lane(a, 0usize) == 12u8) +% one(simd_lane(b, 1usize) == 12u8) +% one(simd_lane(c, 2usize) == 12u8)
}
