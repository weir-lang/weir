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
fn ints(k: i64) -> Int {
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

//> outcome: value 469125512673556674
//> trace:
