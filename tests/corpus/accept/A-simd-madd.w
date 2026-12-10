// corpus.md §5.W.22 A-simd-madd ✅ W-Type: `simd_madd(a, b)` of two `Simd[2n] i16` is the `Simd[n] i32` whose lane `k` is `a[2k] * b[2k] + a[2k+1] * b[2k+1]`, wrapping, and `simd_saturating_madd(a, b)` of a `Simd[2n] u8` by a `Simd[2n] i8` the `Simd[n] i16` of those sums clamped to `i16`, at 2 to 64 operand lanes, each lane equal to its scalar formula (decision 7515)
// Operand lane `k` is `37k + s` (wrapping) at the operand's lane type, times 41 or 113 for the 32-lane `i16` ones, so signs and magnitudes vary; lanes 0 and 1 of those are -32768, whose sum 2^31 wraps to -2^31, and lanes 0 to 3 of the 64-lane byte operands are 255 by 127 and 255 by -128, clamped to 32767 and -32768. Every lane matches its formula (1 + 16 + 4 + 32 = 53), and the three edge lanes are as said (3): 56.
//~ OUTCOME value 56
//~ EVERY value 56
fn one(ok: Bool) -> Int { if ok { 1 } else { 0 } }

fn w(k: usize, s: usize) -> i16 { wrap<usize, i16>(k *% 37usize +% s) }
fn u(k: usize, s: usize) -> u8 { wrap<usize, u8>(k *% 37usize +% s) }
fn i(k: usize, s: usize) -> i8 { wrap<usize, i8>(k *% 37usize +% s) }

// The pair `(x0, y0), (x1, y1)`'s products added, exactly, as an `i64`.
fn pair(x0: i64, y0: i64, x1: i64, y1: i64) -> i64 { x0 *% y0 +% x1 *% y1 }

// Result lane `k`'s pair of products: operand lanes `2k` and `2k + 1`.
fn pw(a: Simd[32] i16, b: Simd[32] i16, k: usize) -> i64 {
    let j = 2usize *% k;
    let j1 = j +% 1usize;
    if j < 32usize {
        if j1 < 32usize {
            pair(from<i16, i64>(simd_lane(a, j)), from<i16, i64>(simd_lane(b, j)), from<i16, i64>(simd_lane(a, j1)), from<i16, i64>(simd_lane(b, j1)))
        } else { 0i64 }
    } else { 0i64 }
}
fn pb8(a: Simd[8] u8, b: Simd[8] i8, k: usize) -> i64 {
    let j = 2usize *% k;
    let j1 = j +% 1usize;
    if j < 8usize {
        if j1 < 8usize {
            pair(from<u8, i64>(simd_lane(a, j)), from<i8, i64>(simd_lane(b, j)), from<u8, i64>(simd_lane(a, j1)), from<i8, i64>(simd_lane(b, j1)))
        } else { 0i64 }
    } else { 0i64 }
}
fn pb64(a: Simd[64] u8, b: Simd[64] i8, k: usize) -> i64 {
    let j = 2usize *% k;
    let j1 = j +% 1usize;
    if j < 64usize {
        if j1 < 64usize {
            pair(from<u8, i64>(simd_lane(a, j)), from<i8, i64>(simd_lane(b, j)), from<u8, i64>(simd_lane(a, j1)), from<i8, i64>(simd_lane(b, j1)))
        } else { 0i64 }
    } else { 0i64 }
}

fn words2() -> Int {
    let a = simd_from_array([w(0usize, 9000usize), w(1usize, 9000usize)]);
    let b = simd_from_array([w(0usize, 60000usize), w(1usize, 60000usize)]);
    let r = simd_madd(a, b);
    let x = pair(from<i16, i64>(simd_lane(a, 0usize)), from<i16, i64>(simd_lane(b, 0usize)), from<i16, i64>(simd_lane(a, 1usize)), from<i16, i64>(simd_lane(b, 1usize)));
    one(simd_lane(r, 0usize) == wrap<i64, i32>(x))
}

fn words32() -> Int {
    let min = wrap<u16, i16>(32768u16);
    let a = simd_splat<Simd[32] i16>(0i16);
    let b = simd_splat<Simd[32] i16>(0i16);
    let k = 0usize;
    loop {
        if k < 32usize { a = simd_with_lane(a, k, w(k, 1000usize) *% 41i16); b = simd_with_lane(b, k, w(k, 7usize) *% 113i16); k = k +% 1usize } else { break }
    };
    let a = simd_with_lane(simd_with_lane(a, 0usize, min), 1usize, min);
    let b = simd_with_lane(simd_with_lane(b, 0usize, min), 1usize, min);
    let r = simd_madd(a, b);
    let ok = one(simd_lane(r, 0usize) == wrap<u32, i32>(2147483648u32));
    let k = 0usize;
    loop {
        if k < 16usize { ok = ok +% one(simd_lane(r, k) == wrap<i64, i32>(pw(a, b, k))); k = k +% 1usize } else { break }
    };
    ok
}

fn bytes8() -> Int {
    let a = simd_splat<Simd[8] u8>(0u8);
    let b = simd_splat<Simd[8] i8>(0i8);
    let k = 0usize;
    loop {
        if k < 8usize { a = simd_with_lane(a, k, u(k, 200usize)); b = simd_with_lane(b, k, i(k, 90usize)); k = k +% 1usize } else { break }
    };
    let r = simd_saturating_madd(a, b);
    let ok = 0;
    let k = 0usize;
    loop {
        if k < 4usize { ok = ok +% one(simd_lane(r, k) == sat<i64, i16>(pb8(a, b, k))); k = k +% 1usize } else { break }
    };
    ok
}

fn bytes64() -> Int {
    let min = wrap<u8, i8>(128u8);
    let a = simd_splat<Simd[64] u8>(255u8);
    let b = simd_splat<Simd[64] i8>(127i8);
    let k = 4usize;
    loop {
        if k < 64usize { a = simd_with_lane(a, k, u(k, 3usize)); b = simd_with_lane(b, k, i(k, 250usize)); k = k +% 1usize } else { break }
    };
    let b = simd_with_lane(simd_with_lane(b, 2usize, min), 3usize, min);
    let r = simd_saturating_madd(a, b);
    let ok = one(simd_lane(r, 0usize) == 32767i16) +% one(simd_lane(r, 1usize) == wrap<u16, i16>(32768u16));
    let k = 0usize;
    loop {
        if k < 32usize { ok = ok +% one(simd_lane(r, k) == sat<i64, i16>(pb64(a, b, k))); k = k +% 1usize } else { break }
    };
    ok
}

fn main() -> Int {
    words2() +% words32() +% bytes8() +% bytes64()
}
