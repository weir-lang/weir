// `fmin`/`fmax` are `minimumNumber`/`maximumNumber`:
// Replaces tests/native/floats.rs `ZEROS`.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn b(x: Bool) -> Int { if x { 1 } else { 0 } }
fn bits(x: f64) -> Int { wrap<u64, Int>(fto_bits(x)) }
fn bits32(x: f32) -> Int { from<u32, Int>(fto_bits(x)) }

fn zeros(s: f64) -> Int {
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

//> outcome: value 8951430066060611584
//> trace:
