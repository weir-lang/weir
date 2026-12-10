//! Floats natively (systems.md §1.7, decision 3863), where the corpus does not pin them: the
//! printed layout, signed zeros through `fmin`/`fmax`, every float built-in, and conversions at
//! their boundaries, each built at -O0 and -O2 against the interpreter. Each program computes
//! its values twice, from constants (which -O2 folds) and from a `coin()`-chosen scale (which it
//! cannot), so folding never changes a result.

use std::path::Path;
use std::process::Command;

use weir::float;
use weir::syntax::FloatTy;

use super::common::{OutputWithin, RUN_LIMIT, Rng, Scratch, TOOL_LIMIT};
use super::{all_in_slice, in_slice};

/// Outcomes printed as `float::display` prints them: signed zero, the bounds of fixed
/// notation, subnormals of both types, NaN, an infinity, `f32`'s largest value.
#[test]
fn float_outcome_layout_differential() {
    let cases = [
        ("neg-zero", "fn main() -> f64 { fneg(0.0) }"),
        ("1e16", "fn main() -> f64 { 1e16 }"),
        ("1e15", "fn main() -> f64 { fmul(1e15, 1.0) }"),
        ("1e-5-f32", "fn main() -> f32 { 0.00001f32 }"),
        ("1e-4", "fn main() -> f64 { 0.0001 }"),
        (
            "f32-subnormal",
            "fn main() -> f32 { ffrom_bits<f32>(1u32) }",
        ),
        (
            "f64-subnormal",
            "fn main() -> f64 { ffrom_bits<f64>(1u64) }",
        ),
        ("nan", "fn main() -> f64 { fdiv(0.0, 0.0) }"),
        (
            "neg-inf-f32",
            "fn main() -> f32 { fdiv(fneg(1.0f32), 0.0f32) }",
        ),
        (
            "f32-max",
            "fn main() -> f32 { 340282350000000000000000000000000000000.0f32 }",
        ),
        ("f32-as-f64", "fn main() -> f64 { from<f32, f64>(0.1f32) }"),
        ("2^24-f32", "fn main() -> f32 { 16777216.0f32 }"),
        ("e17", "fn main() -> f64 { 123456789012345680.0 }"),
    ];
    all_in_slice(&cases);
}

/// A result's bits folded into one `Int`, so any differing bit changes the outcome.
const MIX: &str = "fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn b(x: Bool) -> Int { if x { 1 } else { 0 } }
fn bits(x: f64) -> Int { wrap<u64, Int>(fto_bits(x)) }
fn bits32(x: f32) -> Int { from<u32, Int>(fto_bits(x)) }
";

/// `fmin`/`fmax` are `minimumNumber`/`maximumNumber`: `-0.0 < +0.0` in either order, a NaN
/// operand ignored; the other operations' signs of zero.
const ZEROS: &str = "fn zeros(s: f64) -> Int {
    let p = fmul(0.0, s);
    let m = fneg(p);
    let n = fdiv(p, p);
    let acc = mix(0, bits(fmin(p, m)));
    let acc = mix(acc, bits(fmin(m, p)));
    let acc = mix(acc, bits(fmax(p, m)));
    let acc = mix(acc, bits(fmax(m, p)));
    let acc = mix(acc, bits(fmin(n, m)));
    let acc = mix(acc, bits(fmax(p, n)));
    let acc = mix(acc, b(fis_nan(fmin(n, n))));
    let acc = mix(acc, b(fis_nan(fmax(n, n))));
    let acc = mix(acc, bits(fmin(fmul(1.5, s), fmul(fneg(2.5), s))));
    let acc = mix(acc, bits(fmax(fdiv(fneg(1.0), p), fdiv(1.0, m))));
    let p32 = nearest<f64, f32>(p);
    let m32 = fneg(p32);
    let n32 = fdiv(p32, p32);
    let acc = mix(acc, bits32(fmin(p32, m32)));
    let acc = mix(acc, bits32(fmin(m32, p32)));
    let acc = mix(acc, bits32(fmax(m32, p32)));
    let acc = mix(acc, bits32(fmax(p32, m32)));
    let acc = mix(acc, bits32(fmin(n32, m32)));
    let acc = mix(acc, bits32(fmax(n32, m32)));
    let acc = mix(acc, b(fis_nan(fmin(n32, n32))));
    let acc = mix(acc, bits(fround(fmul(fneg(0.4), s))));
    let acc = mix(acc, bits(ftrunc(fmul(fneg(0.5), s))));
    let acc = mix(acc, bits(fceil(fmul(fneg(0.5), s))));
    let acc = mix(acc, bits(ffloor(m)));
    let acc = mix(acc, bits(fsqrt(m)));
    let acc = mix(acc, bits(frem(fneg(s), s)));
    let acc = mix(acc, bits(fmul_add(m, s, p)));
    let acc = mix(acc, bits(fadd(m, p)));
    let acc = mix(acc, bits(fsub(m, p)));
    let acc = mix(acc, bits(fabs(m)));
    let acc = mix(acc, b(m == p));
    mix(acc, b(m < p))
}
fn main() -> Int {
    let s = if coin() { 1.0 } else { 3.0 };
    mix(zeros(1.0), zeros(s))
}
";

/// Every float built-in at both types: correct rounding, `fround`'s ties away from zero,
/// `frem` of a huge dividend, overflow to infinity, gradual underflow, `ffrom_bits` of a NaN
/// (only tested, never printed: a NaN's bits are unspecified), the ordered comparisons.
const OPS: &str = "fn ops(s: f64) -> Int {
    let a = fmul(0.1, s);
    let c = fmul(3.0, s);
    let acc = mix(0, bits(fadd(a, 0.2)));
    let acc = mix(acc, bits(fsub(a, 0.3)));
    let acc = mix(acc, bits(fdiv(1.0, c)));
    let acc = mix(acc, bits(fsqrt(c)));
    let acc = mix(acc, bits(frem(fmul(7.5, s), 2.0)));
    let acc = mix(acc, bits(frem(fmul(fneg(1e300), s), 3.0)));
    let acc = mix(acc, bits(fmul_add(a, c, fneg(0.3))));
    let acc = mix(acc, bits(fround(fmul(2.5, s))));
    let acc = mix(acc, bits(fround(fmul(fneg(2.5), s))));
    let acc = mix(acc, bits(fround(fmul(0.49999999999999994, s))));
    let acc = mix(acc, bits(ffloor(fmul(fneg(2.5), s))));
    let acc = mix(acc, bits(fceil(fmul(2.1, s))));
    let acc = mix(acc, bits(ftrunc(fmul(fneg(2.9), s))));
    let acc = mix(acc, bits(fmin(a, c)));
    let acc = mix(acc, bits(fmax(a, c)));
    let acc = mix(acc, bits(fmul(fmul(1e308, s), 10.0)));
    let acc = mix(acc, bits(fmul(fmul(5e-324, s), 0.5)));
    let acc = mix(acc, b(fis_nan(ffrom_bits<f64>(9218868437227405313u64))));
    let x = nearest<f64, f32>(a);
    let y = nearest<f64, f32>(c);
    let acc = mix(acc, bits32(fadd(x, 0.2f32)));
    let acc = mix(acc, bits32(fadd(fmul(100000000.0f32, y), 1.0f32)));
    let acc = mix(acc, bits32(fdiv(1.0f32, y)));
    let acc = mix(acc, bits32(fsqrt(y)));
    let acc = mix(acc, bits32(frem(fmul(7.5f32, y), 2.0f32)));
    let acc = mix(acc, bits32(fmul_add(x, y, fneg(0.3f32))));
    let acc = mix(acc, bits32(fround(fmul(0.5f32, y))));
    let acc = mix(acc, bits32(ffloor(fneg(x))));
    let acc = mix(acc, bits32(fceil(x)));
    let acc = mix(acc, bits32(ftrunc(fneg(y))));
    let acc = mix(acc, bits32(fabs(fneg(x))));
    let acc = mix(acc, bits32(fmin(x, y)));
    let acc = mix(acc, bits32(fmax(x, y)));
    let acc = mix(acc, bits32(fmul(fmul(3e38f32, y), 2.0f32)));
    let acc = mix(acc, b(fis_nan(ffrom_bits<f32>(2139095041u32))));
    let acc = mix(acc, b(x < y));
    let acc = mix(acc, b(fneg(x) >= fneg(y)));
    let acc = mix(acc, b(fneg(x) <= fneg(x)));
    mix(acc, b(fdiv(c, 0.0) > 1e308))
}
fn main() -> Int {
    let s = if coin() { 1.0 } else { 3.0 };
    mix(ops(1.0), ops(s))
}
";

/// Option results as `Int`s, `-1` for `None`.
const OPTS: &str =
    "fn f64s(o: Option<f64>) -> Int { match o { Some(x) => bits(x), None => 0 -% 1 } }
fn f32s(o: Option<f32>) -> Int { match o { Some(x) => bits32(x), None => 0 -% 1 } }
fn i64s(o: Option<i64>) -> Int { match o { Some(x) => from<i64, Int>(x), None => 0 -% 1 } }
fn u64s(o: Option<u64>) -> Int { match o { Some(x) => wrap<u64, Int>(x), None => 0 -% 1 } }
fn i32s(o: Option<i32>) -> Int { match o { Some(x) => from<i32, Int>(x), None => 0 -% 1 } }
fn u8s(o: Option<u8>) -> Int { match o { Some(x) => from<u8, Int>(x), None => 0 -% 1 } }
fn i8s(o: Option<i8>) -> Int { match o { Some(x) => from<i8, Int>(x), None => 0 -% 1 } }
";

/// Integer to float: `try_from` at `2^53 ± 1`, `i64`'s and `u64`'s bounds (`i64::MAX` and
/// `u64::MAX` round up to a power of two just past the source's range), `2^24 + 1` as `f32`;
/// `nearest` of the same, ties to even.
const INT_TO_FLOAT: &str = "fn ints(k: i64) -> Int {
    let t53 = 9007199254740992i64 +% k;
    let acc = mix(0, f64s(try_from<i64, f64>(t53)));
    let acc = mix(acc, f64s(try_from<i64, f64>(t53 +% 1i64)));
    let acc = mix(acc, f64s(try_from<i64, f64>(t53 -% 1i64)));
    let acc = mix(acc, f64s(try_from<i64, f64>(0i64 -% t53 -% 1i64)));
    let min = 0i64 -% 9223372036854775807i64 -% 1i64 +% k;
    let max = 9223372036854775807i64 -% k;
    let acc = mix(acc, f64s(try_from<i64, f64>(min)));
    let acc = mix(acc, f32s(try_from<i64, f32>(min)));
    let acc = mix(acc, f64s(try_from<i64, f64>(max)));
    let acc = mix(acc, f32s(try_from<i64, f32>(max)));
    let umax = 18446744073709551615u64 -% wrap<i64, u64>(k);
    let acc = mix(acc, f64s(try_from<u64, f64>(umax)));
    let acc = mix(acc, f32s(try_from<u64, f32>(umax)));
    let acc = mix(acc, f64s(try_from<u64, f64>(9223372036854775808u64 +% wrap<i64, u64>(k))));
    let acc = mix(acc, bits(nearest<u64, f64>(umax)));
    let acc = mix(acc, bits32(nearest<u64, f32>(umax)));
    let acc = mix(acc, bits32(nearest<i64, f32>(min)));
    let acc = mix(acc, bits(nearest<i64, f64>(t53 +% 1i64)));
    let acc = mix(acc, bits(nearest<i64, f64>(t53 +% 3i64)));
    let t24 = 16777216i32 +% wrap<i64, i32>(k);
    let acc = mix(acc, f32s(try_from<i32, f32>(t24)));
    let acc = mix(acc, f32s(try_from<i32, f32>(t24 +% 1i32)));
    let acc = mix(acc, f32s(try_from<u32, f32>(4294967295u32 -% wrap<i64, u32>(k))));
    let acc = mix(acc, bits32(nearest<u32, f32>(4294967295u32 -% wrap<i64, u32>(k))));
    mix(acc, f64s(try_from<Int, f64>(from<i64, Int>(min))))
}
fn main() -> Int {
    let k = if coin() { 0i64 } else { 2i64 };
    mix(ints(0i64), ints(k))
}
";

/// Float to integer: `try_from` of `±0.5`, `-0.0`, `255.5`, NaN, `±inf`, `-1e300`, each
/// type's bounds and the largest float below them; `sat` clamping, NaN to 0; `nearest` and
/// `from` between the float types (overflow to infinity, ties to even, underflow to zero).
const FLOAT_TO_INT: &str = "fn floats(s: f64) -> Int {
    let n = fdiv(fmul(0.0, s), 0.0);
    let inf = fdiv(s, 0.0);
    let acc = mix(0, i64s(try_from<f64, i64>(fmul(0.5, s))));
    let acc = mix(acc, i64s(try_from<f64, i64>(fmul(fneg(0.5), s))));
    let acc = mix(acc, i64s(try_from<f64, i64>(fmul(fneg(0.0), s))));
    let acc = mix(acc, i64s(try_from<f64, i64>(fmul(9223372036854775808.0, s))));
    let acc = mix(acc, i64s(try_from<f64, i64>(fmul(fneg(9223372036854775808.0), s))));
    let acc = mix(acc, i64s(try_from<f64, i64>(fmul(9223372036854774784.0, s))));
    let acc = mix(acc, i64s(try_from<f64, i64>(n)));
    let acc = mix(acc, i64s(try_from<f64, i64>(inf)));
    let acc = mix(acc, i64s(try_from<f64, i64>(fneg(inf))));
    let acc = mix(acc, i64s(try_from<f64, i64>(fmul(fneg(1e300), s))));
    let acc = mix(acc, u64s(try_from<f64, u64>(fmul(18446744073709549568.0, s))));
    let acc = mix(acc, u64s(try_from<f64, u64>(fmul(18446744073709551616.0, s))));
    let acc = mix(acc, u64s(try_from<f64, u64>(fmul(fneg(0.0), s))));
    let acc = mix(acc, u64s(try_from<f64, u64>(fneg(s))));
    let acc = mix(acc, u8s(try_from<f64, u8>(fmul(255.0, s))));
    let acc = mix(acc, u8s(try_from<f64, u8>(fmul(255.5, s))));
    let acc = mix(acc, u8s(try_from<f64, u8>(fmul(256.0, s))));
    let acc = mix(acc, u8s(try_from<f64, u8>(fmul(85.0, s))));
    let acc = mix(acc, i8s(try_from<f64, i8>(fmul(fneg(128.0), s))));
    let acc = mix(acc, i8s(try_from<f64, i8>(fmul(fneg(129.0), s))));
    let acc = mix(acc, i8s(try_from<f64, i8>(fmul(127.0, s))));
    let acc = mix(acc, i8s(try_from<f64, i8>(fmul(128.0, s))));
    let s32 = nearest<f64, f32>(s);
    let acc = mix(acc, i32s(try_from<f32, i32>(fmul(2147483648.0f32, s32))));
    let acc = mix(acc, i32s(try_from<f32, i32>(fmul(fneg(2147483648.0f32), s32))));
    let acc = mix(acc, i32s(try_from<f32, i32>(fmul(2147483520.0f32, s32))));
    let acc = mix(acc, u64s(try_from<f32, u64>(fmul(18446742974197923840.0f32, s32))));
    let acc = mix(acc, u64s(try_from<f32, u64>(fmul(18446744073709551616.0f32, s32))));
    let acc = mix(acc, i32s(try_from<f32, i32>(fmul(0.5f32, s32))));
    let acc = mix(acc, sat<f64, Int>(n));
    let acc = mix(acc, sat<f64, Int>(inf));
    let acc = mix(acc, sat<f64, Int>(fneg(inf)));
    let acc = mix(acc, sat<f64, Int>(fmul(fneg(1e300), s)));
    let acc = mix(acc, sat<f64, Int>(fmul(9223372036854775808.0, s)));
    let acc = mix(acc, sat<f64, Int>(fmul(fneg(2.9), s)));
    let acc = mix(acc, wrap<u64, Int>(sat<f64, u64>(fmul(1e300, s))));
    let acc = mix(acc, wrap<u64, Int>(sat<f64, u64>(fmul(fneg(1.0), s))));
    let acc = mix(acc, from<u8, Int>(sat<f64, u8>(fmul(255.9, s))));
    let acc = mix(acc, from<u8, Int>(sat<f64, u8>(fmul(300.0, s))));
    let acc = mix(acc, from<i32, Int>(sat<f32, i32>(fmul(3e9f32, s32))));
    let acc = mix(acc, from<i32, Int>(sat<f32, i32>(fdiv(fmul(0.0f32, s32), 0.0f32))));
    let acc = mix(acc, bits32(nearest<f64, f32>(fmul(1e300, s))));
    let acc = mix(acc, bits32(nearest<f64, f32>(fmul(1.0000000596046448, s))));
    let acc = mix(acc, bits32(nearest<f64, f32>(fmul(1.0000001788139343, s))));
    let acc = mix(acc, bits32(nearest<f64, f32>(fmul(1e-46, s))));
    let acc = mix(acc, bits32(nearest<f64, f32>(fmul(fneg(0.0), s))));
    let acc = mix(acc, bits(from<f32, f64>(fmul(fneg(0.1f32), s32))));
    mix(acc, bits(nearest<f32, f64>(ffrom_bits<f32>(1u32))))
}
fn main() -> Int {
    let s = if coin() { 1.0 } else { 3.0 };
    mix(floats(1.0), floats(s))
}
";

#[test]
fn float_signed_zero_differential() {
    in_slice("float-zeros", &format!("{MIX}{ZEROS}"));
}

#[test]
fn float_ops_differential() {
    in_slice("float-ops", &format!("{MIX}{OPS}"));
}

#[test]
fn float_conversion_bounds_differential() {
    all_in_slice(&[
        ("int-to-float", &format!("{MIX}{OPTS}{INT_TO_FLOAT}")),
        ("float-to-int", &format!("{MIX}{OPTS}{FLOAT_TO_INT}")),
    ]);
}

/// A `const` NaN of each type, a constant LLVM must parse as one (an `f32` NaN's bits are
/// written as a `double`'s).
#[test]
fn float_const_nan_differential() {
    in_slice(
        "float-const-nan",
        "const N: f32 = fdiv(0.0f32, 0.0f32);
const M: f64 = fdiv(0.0, 0.0);
fn main() -> Int { if fis_nan(N) { if fis_nan(M) { 3 } else { 1 } } else { 0 } }
",
    );
}

/// Floats where layout and calling conventions place them: user enum payloads beside narrower
/// fields, a `Mutex` payload through closures, raw pointer reads and writes, a handler's state
/// and op, a frame across a suspension, a closure's parameter and result.
#[test]
fn float_places_differential() {
    in_slice(
        "float-places",
        "enum Shape: forget copy { Dot, Circle(f32, f64), Pair(u8, f32) }
effect Scale { tail op scale(x: f64) -> f64; }
handler By(k: f64) for Scale { tail scale(x: f64) { fmul(x, self.k) } }
fn area(s: Shape) -> f64 {
    match s { Dot => 0.0, Circle(r, pi) => fmul(pi, from<f32, f64>(fmul(r, r))), Pair(n, w) => fmul(from<u8, f64>(n), from<f32, f64>(w)) }
}
fn susp[io: Io](x: f64, y: f32) -> f64 { let z = fadd(x, 1.0); io.readable(); fadd(z, from<f32, f64>(y)) }
fn main[al: Alloc, fr: Free, l: Lock]() -> f64 {
    let a = arc[al](mutex(1.5));
    l.with_lock(&*a, |p: &mut f64| -> Unit { *p = fmul(*p, 2.0) });
    let m = l.with_lock(&*a, |p: &mut f64| -> f64 { *p });
    destroy a;
    let raw = alloc_raw<f32>[al](2usize);
    let r = unsafe { ptr_write(raw, 0.25f32); ptr_write(ptr_offset(raw, 1usize), 0.5f32); fadd(ptr_read(raw), ptr_read(ptr_offset(raw, 1usize))) };
    unsafe { free_raw[fr](raw, 2usize) };
    let s = if coin() { Circle(2.0f32, 3.141592653589793) } else { Pair(3u8, 0.1f32) };
    let sc = with b = By(0.5) { b.scale(area(s)) };
    let q = with io = LocalExecutor { susp[io](0.125, 2.5f32) };
    let f = |x: f64| -> f64 { fmul(x, 3.0) };
    fadd(fadd(fadd(m, from<f32, f64>(r)), sc), fadd(q, f(0.1)))
}
",
    );
}

/// Values whose display is easy to get wrong: every power of two (where the rounding interval
/// is lopsided, so the closest digits of a length may not read back while their neighbour
/// does) with its neighbours, every power of ten and the float below it, subnormals, the bounds
/// of fixed notation, and random bits of both types.
fn display_values() -> Vec<(FloatTy, u64)> {
    let mut v = Vec::new();
    for e in 0..2047u64 {
        for m in [0, 1, (1 << 52) - 1] {
            v.push((FloatTy::F64, (e << 52) | m));
        }
    }
    for e in 0..255u64 {
        for m in [0, 1, (1 << 23) - 1] {
            v.push((FloatTy::F32, (e << 23) | m));
        }
    }
    for k in -324..=308 {
        let x: f64 = format!("1e{k}").parse().expect("a power of ten");
        v.push((FloatTy::F64, x.to_bits()));
        v.push((FloatTy::F64, x.to_bits().saturating_sub(1)));
    }
    for k in -45..=38 {
        let x: f32 = format!("1e{k}").parse().expect("a power of ten");
        v.push((FloatTy::F32, u64::from(x.to_bits())));
        v.push((FloatTy::F32, u64::from(x.to_bits().saturating_sub(1))));
    }
    let named = [
        1e15,
        1e16,
        9999999999999998.0,
        0.0001,
        9.9999e-5,
        0.1,
        0.3,
        1.0 / 3.0,
        123456.789,
        f64::MAX,
        f64::MIN_POSITIVE,
        -0.0,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ];
    v.extend(named.map(|x| (FloatTy::F64, x.to_bits())));
    let mut rng = Rng::new(0x5eed_f10a);
    for _ in 0..20_000 {
        v.push((FloatTy::F64, rng.next()));
        v.push((FloatTy::F32, rng.next() & 0xffff_ffff));
        // Short decimals, the values programs write.
        let x: f64 = format!("{}e{}", rng.below(100_000), rng.below(60) as i64 - 30)
            .parse()
            .expect("a decimal");
        v.push((FloatTy::F64, x.to_bits()));
        v.push((FloatTy::F32, u64::from((x as f32).to_bits())));
    }
    v
}

/// `weir_rt_print_float` prints every value as `float::display` does (the interpreter's
/// `outcome: value` text): the runtime linked into a harness that prints each value it reads.
#[test]
fn float_display_matches_interpreter() {
    const HARNESS: &str = r#"#include <stdint.h>
#include <stdio.h>
size_t weir_rt_print_float(char *buf, uint64_t bits, uint8_t f32);
int main(int argc, char **argv) {
    FILE *in = fopen(argv[1], "r");
    unsigned long long bits;
    unsigned f32;
    char buf[32];
    while (fscanf(in, "%llx %u", &bits, &f32) == 2) {
        weir_rt_print_float(buf, bits, (uint8_t)f32);
        puts(buf);
    }
    return 0;
}
"#;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = Scratch::new("float-display");
    let (harness, bin, input) = (dir.join("h.c"), dir.join("h"), dir.join("values"));
    std::fs::write(&harness, HARNESS).expect("write harness");
    let values = display_values();
    let text: String = (values.iter())
        .map(|(ft, b)| format!("{b:x} {}\n", u8::from(*ft == FloatTy::F32)))
        .collect();
    std::fs::write(&input, text).expect("write values");
    let built = Command::new(weir::native::clang())
        .args(["-std=c11", "-O2", "-pthread"])
        .arg(root.join("src/native/rt.c"))
        .arg(root.join("src/native/rt_dev.c"))
        .arg(&harness)
        .args(["-lm", "-o"])
        .arg(&bin)
        .output_within(TOOL_LIMIT)
        .expect("run clang");
    assert!(
        built.status.success(),
        "clang failed to build the display harness\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let out = Command::new(&bin)
        .arg(&input)
        .output_within(RUN_LIMIT)
        .expect("run harness");
    assert!(out.status.success(), "harness failed");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let got: Vec<&str> = stdout.lines().collect();
    assert_eq!(got.len(), values.len(), "one line per value");
    let wrong: Vec<String> = (values.iter().zip(&got))
        .filter_map(|(&(ft, b), g)| {
            let want = float::display(ft, b);
            (want != *g).then(|| format!("{ft} {b:#x}: runtime `{g}`, interpreter `{want}`"))
        })
        .collect();
    assert!(
        wrong.is_empty(),
        "{} of {} values differ:\n{}",
        wrong.len(),
        values.len(),
        wrong[..wrong.len().min(40)].join("\n")
    );
}
