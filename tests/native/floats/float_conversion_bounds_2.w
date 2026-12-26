// Replaces tests/native/floats.rs `float_conversion_bounds_differential`.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn b(x: Bool) -> Int { if x { 1 } else { 0 } }
fn bits(x: f64) -> Int { wrap<u64, Int>(fto_bits(x)) }
fn bits32(x: f32) -> Int { from<u32, Int>(fto_bits(x)) }
fn f64s(o: Option<f64>) -> Int { match o { Some(x) => bits(x), None => 0 -% 1 } }
fn f32s(o: Option<f32>) -> Int { match o { Some(x) => bits32(x), None => 0 -% 1 } }
fn i64s(o: Option<i64>) -> Int { match o { Some(x) => from<i64, Int>(x), None => 0 -% 1 } }
fn u64s(o: Option<u64>) -> Int { match o { Some(x) => wrap<u64, Int>(x), None => 0 -% 1 } }
fn i32s(o: Option<i32>) -> Int { match o { Some(x) => from<i32, Int>(x), None => 0 -% 1 } }
fn u8s(o: Option<u8>) -> Int { match o { Some(x) => from<u8, Int>(x), None => 0 -% 1 } }
fn i8s(o: Option<i8>) -> Int { match o { Some(x) => from<i8, Int>(x), None => 0 -% 1 } }
fn floats(s: f64) -> Int {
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

//> outcome: value -1331967711975084742
//> trace:
