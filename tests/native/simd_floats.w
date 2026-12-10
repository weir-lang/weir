// Float lanes natively (`simd.rs`): every float built-in lane by lane at `f64`, NaN and signed
// zeros in the lanes, ordered comparisons to masks, pairwise `simd_reduce_*` at `f64` and `f32`;
// lane-wise conversions, `try_from` all or nothing; masks in a struct, through a borrow, as an
// argument and a result, at 1, 2, 16 and 64 lanes. A NaN's bits are unspecified, so `bits`
// folds every NaN to one value.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn b(x: Bool) -> Int { if x { 1 } else { 0 } }
fn bits(x: f64) -> Int { if fis_nan(x) { 7 } else { wrap<u64, Int>(fto_bits(x)) } }
fn bits32(x: f32) -> Int { if fis_nan(x) { 7 } else { from<u32, Int>(fto_bits(x)) } }
fn lanes(v: Simd[4] f64) -> Int {
    let acc = mix(0, bits(simd_lane(v, 0usize)));
    let acc = mix(acc, bits(simd_lane(v, 1usize)));
    let acc = mix(acc, bits(simd_lane(v, 2usize)));
    mix(acc, bits(simd_lane(v, 3usize)))
}
fn floats(s: f64) -> Int {
    let n = fdiv(fmul(0.0, s), fmul(0.0, s));
    let z = fmul(0.0, s);
    let v = simd_with_lane(simd_splat<Simd[4] f64>(s), 1usize, fneg(z));
    let v = simd_with_lane(v, 2usize, fdiv(1.0, 3.0));
    let v = simd_with_lane(v, 3usize, fmul(s, 1e300));
    let w = simd_with_lane(simd_reverse(v), 0usize, n);
    let acc = mix(0, lanes(fadd(v, w)));
    let acc = mix(acc, lanes(fsub(v, w)));
    let acc = mix(acc, lanes(fmul(v, w)));
    let acc = mix(acc, lanes(fdiv(v, w)));
    let acc = mix(acc, lanes(frem(v, w)));
    let acc = mix(acc, lanes(fneg(v)));
    let acc = mix(acc, lanes(fabs(v)));
    let acc = mix(acc, lanes(fsqrt(v)));
    let acc = mix(acc, lanes(ffloor(v)));
    let acc = mix(acc, lanes(fceil(v)));
    let acc = mix(acc, lanes(ftrunc(v)));
    let acc = mix(acc, lanes(fround(v)));
    let acc = mix(acc, lanes(fmul_add(v, w, v)));
    let acc = mix(acc, lanes(fmin(v, w)));
    let acc = mix(acc, lanes(fmax(v, w)));
    let acc = mix(acc, sat<u64, Int>(mask_bits(fis_nan(w))));
    let acc = mix(acc, sat<u64, Int>(mask_bits(simd_eq(v, w))));
    let acc = mix(acc, sat<u64, Int>(mask_bits(simd_lt(v, w))));
    let acc = mix(acc, sat<u64, Int>(mask_bits(simd_le(v, w))));
    let acc = mix(acc, sat<u64, Int>(mask_bits(simd_gt(v, w))));
    let acc = mix(acc, sat<u64, Int>(mask_bits(simd_ge(v, w))));
    let acc = mix(acc, bits(simd_reduce_add(v)));
    let acc = mix(acc, bits(simd_reduce_min(v)));
    let acc = mix(acc, bits(simd_reduce_max(v)));
    let acc = mix(acc, bits(simd_reduce_min(w)));
    let acc = mix(acc, bits(simd_reduce_max(w)));
    let acc = mix(acc, lanes(simd_select(fis_nan(w), v, w)));
    let f = simd_with_lane(simd_splat<Simd[8] f32>(nearest<f64, f32>(s)), 3usize, 0.1f32);
    let f = simd_with_lane(f, 6usize, fneg(nearest<f64, f32>(z)));
    let acc = mix(acc, bits32(simd_reduce_add(f)));
    let acc = mix(acc, bits32(simd_reduce_min(f)));
    let acc = mix(acc, bits32(simd_reduce_max(fneg(f))));
    let acc = mix(acc, sat<u64, Int>(mask_bits(simd_lt(f, simd_splat<Simd[8] f32>(1.0f32)))));
    acc
}
fn i32s(o: Option<Simd[4] i32>) -> Int { match o { Some(v) => from<i32, Int>(simd_reduce_add(v)) *% 7 +% from<i32, Int>(simd_lane(v, 3usize)), None => 0 -% 1 } }
fn i8s(o: Option<Simd[4] i8>) -> Int { match o { Some(v) => from<i8, Int>(simd_reduce_xor(v)), None => 0 -% 1 } }
fn f64s(o: Option<Simd[4] f64>) -> Int { match o { Some(v) => lanes(v), None => 0 -% 1 } }
fn convs(s: f64) -> Int {
    let v = simd_with_lane(simd_splat<Simd[4] f64>(s), 1usize, fneg(2.5));
    let v = simd_with_lane(v, 2usize, 1e10);
    let v = simd_with_lane(v, 3usize, fdiv(fmul(0.0, s), 0.0));
    let acc = mix(0, from<i32, Int>(simd_reduce_xor(sat<Simd[4] f64, Simd[4] i32>(v))));
    let acc = mix(acc, from<u8, Int>(simd_reduce_xor(sat<Simd[4] f64, Simd[4] u8>(v))));
    let n = nearest<Simd[4] f64, Simd[4] f32>(v);
    let acc = mix(acc, bits32(simd_reduce_add(n)));
    let i = simd_with_lane(simd_splat<Simd[4] i32>(sat<f64, i32>(s)), 1usize, 300i32);
    let i = simd_with_lane(i, 2usize, sat<Int, i32>(0 -% 70000));
    let acc = mix(acc, from<i64, Int>(simd_reduce_add(from<Simd[4] i32, Simd[4] i64>(i))));
    let acc = mix(acc, from<i8, Int>(simd_reduce_xor(wrap<Simd[4] i32, Simd[4] i8>(i))));
    let acc = mix(acc, from<u16, Int>(simd_reduce_max(sat<Simd[4] i32, Simd[4] u16>(i))));
    let acc = mix(acc, lanes(from<Simd[4] i32, Simd[4] f64>(i)));
    let acc = mix(acc, bits32(simd_reduce_add(nearest<Simd[4] i32, Simd[4] f32>(i))));
    let acc = mix(acc, i8s(try_from<Simd[4] i32, Simd[4] i8>(i)));
    let small = simd_with_lane(i, 2usize, sat<Int, i32>(0 -% 70));
    let small = simd_with_lane(small, 1usize, 100i32);
    let acc = mix(acc, i8s(try_from<Simd[4] i32, Simd[4] i8>(small)));
    let acc = mix(acc, i32s(try_from<Simd[4] f64, Simd[4] i32>(v)));
    let whole = simd_with_lane(simd_with_lane(v, 1usize, fneg(2.0)), 3usize, 4.0);
    let acc = mix(acc, i32s(try_from<Simd[4] f64, Simd[4] i32>(whole)));
    let big = simd_with_lane(simd_splat<Simd[4] i64>(sat<f64, i64>(s)), 2usize, 9007199254740993i64);
    let acc = mix(acc, f64s(try_from<Simd[4] i64, Simd[4] f64>(big)));
    let acc = mix(acc, f64s(try_from<Simd[4] i64, Simd[4] f64>(simd_with_lane(big, 2usize, 9007199254740992i64))));
    acc
}
struct Pair: forget copy { m: Mask[16] u8, v: Simd[16] u8, k: u8 }
fn pick(p: &Pair, m: Mask[16] u8) -> Mask[16] u8 { simd_eq(simd_select(m, p.v, simd_splat<Simd[16] u8>(p.k)), p.v) }
fn masks(s: Int) -> Int {
    let v = simd_with_lane(simd_splat<Simd[16] u8>(sat<Int, u8>(s)), 9usize, 7u8);
    let p = Pair { m: simd_eq(v, simd_splat<Simd[16] u8>(7u8)), v: v, k: 7u8 };
    let r = &p;
    let acc = mix(0, sat<u64, Int>(mask_bits(r.m)));
    let acc = mix(acc, sat<u64, Int>(mask_bits(pick(r, simd_gt(v, simd_splat<Simd[16] u8>(50u8))))));
    let big = simd_with_lane(simd_splat<Simd[64] u8>(sat<Int, u8>(s)), 63usize, 1u8);
    let big = simd_with_lane(big, 0usize, 1u8);
    let acc = mix(acc, wrap<u64, Int>(mask_bits(simd_eq(big, simd_splat<Simd[64] u8>(1u8)))));
    let acc = mix(acc, wrap<u64, Int>(mask_bits(at_least2(big))));
    let one = simd_splat<Simd[1] i16>(sat<Int, i16>(s));
    let acc = mix(acc, sat<u64, Int>(mask_bits(simd_gt(one, simd_splat<Simd[1] i16>(0i16)))));
    let acc = mix(acc, from<i16, Int>(simd_reduce_add(one)));
    let wm = simd_lt(simd_splat<Simd[2] f64>(nearest<Int, f64>(s)), simd_splat<Simd[2] f64>(0.0));
    let acc = mix(acc, b(mask_all(wm)) +% b(mask_any(wm)));
    acc
}
fn at_least2(v: Simd[64] u8) -> Mask[64] u8 { simd_ge(v, simd_splat<Simd[64] u8>(2u8)) }
fn main() -> Int {
    let s = if coin() { 100 } else { 3 };
    let f = if coin() { 2.75 } else { fneg(0.5) };
    let acc = mix(floats(f), convs(f));
    mix(acc, masks(s))
}
