// Every float built-in at both types: correct rounding, `fround`'s ties away from zero, `frem` of a
// huge dividend, overflow to infinity, gradual underflow, `ffrom_bits` of a NaN (only tested, never
// printed: a NaN's bits are unspecified), the ordered comparisons.
// Replaces tests/native/floats.rs `OPS`.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn b(x: Bool) -> Int { if x { 1 } else { 0 } }
fn bits(x: f64) -> Int { wrap<u64, Int>(fto_bits(x)) }
fn bits32(x: f32) -> Int { from<u32, Int>(fto_bits(x)) }

fn ops(s: f64) -> Int {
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

//> outcome: value -5827051522011914697
//> trace:
