// corpus.md §5.W.14 A-int-convert-lossless ✅ R-Convert
// `Int` is 64-bit signed (decision 445): `from` into `Int` is lossless from `i8`, `i16`, `i32`, `u8`, `u16`, `u32` and `i64`, and `from` out of `Int` is lossless only to `i64`. `try_from<Int, u8>` is `None` for 300, `wrap` keeps the low bits and `sat` clamps.
//~ OUTCOME value 919
fn widen(x: i32, y: u8) -> Int {
    from<i32, Int>(x) +% from<u8, Int>(y)
}
fn main() -> Int {
    let big: Int = 300;
    let fit: Int = match try_from<Int, u8>(big) {
        Some(b) => from<u8, Int>(b),
        None => 1000,
    };
    let low: Int = from<u8, Int>(wrap<Int, u8>(big));
    let clamped: Int = from<i8, Int>(sat<Int, i8>(0 -% 500));
    let r: i64 = from<Int, i64>(widen(0i32 -% 7i32, 10u8));
    fit +% low +% clamped +% from<i64, Int>(r)
}
