// Replaces tests/native.rs `fixed_width_integers_and_panic_sites_differential`.
fn check_signed() -> i64 {
    let a: i8 = 0i8 -% 120i8;
    let b: i16 = from<i8, i16>(a) -% 1000i16;
    let c: i32 = from<i16, i32>(b) *% 100i32;
    let d: isize = from<i32, isize>(c) +% 7isize;
    let e: i64 = from<isize, i64>(d);
    if a < 0i8 { if b <= 0i16 { if c < 0i32 { if d < 0isize { e } else { 0i64 } } else { 0i64 } } else { 0i64 } } else { 0i64 }
}
fn main() -> u64 {
    let s = check_signed();
    let u1: u8 = wrap<i64, u8>(s);
    let u2: u16 = from<u8, u16>(u1) +% 500u16;
    let u3: u32 = from<u16, u32>(u2) *% 3u32;
    let u4: usize = from<u32, usize>(u3) +% 1usize;
    let u5: u64 = from<usize, u64>(u4);
    let sat_neg = sat<i64, u8>(s);
    let sat_big = sat<u32, i8>(300u32);
    let tf_ok = match try_from<i16, i8>(0i16 -% 100i16) { Some(v) => wrap<i8, u8>(v), None => 0u8 };
    let tf_err = match try_from<i16, u8>(0i16 -% 1i16) { Some(v) => v, None => 9u8 };
    u5 +% from<u8, u64>(sat_neg +% wrap<i8, u8>(sat_big) +% tf_ok +% tf_err)
}

//> outcome: value 1942
//> trace:
