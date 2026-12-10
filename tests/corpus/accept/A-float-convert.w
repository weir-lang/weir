// corpus.md §5.W.21 A-float-convert ✅ R-Convert's float rows: `from` where exact, `try_from` both ways, `sat` truncating and clamping with NaN at 0, `nearest` rounding once
// Bits: `from<i32, f64>(-7i32) == -7.0` (1); `from<f32, f64>(0.5f32) == 0.5` (2); `try_from<i64, f64>` of `2^53 + 1` is `None` (4); `try_from<f64, u8>(255.0)` is `Some(255)` (8) and of `255.5` `None` (16); `sat<f64, i8>(-1e300)` is `-128` (32); `sat<f64, u32>` of NaN is `0` (64); `nearest<i64, f64>` of `2^53 + 1` is `2^53` (128); `nearest<f64, f32>(0.1)` has bits `0x3dcccccd` (256); `sat<f64, i32>(-2.9)` is `-2` (512). Value 1023 (systems.md §1.7, decision 3863).
//~ OUTCOME value 1023
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let a = flag(from<i32, f64>(sat<Int, i32>(0 -% 7)) == fneg(7.0), 1);
    let b = flag(from<f32, f64>(0.5f32) == 0.5, 2);
    let c = match try_from<i64, f64>(9007199254740993i64) { Some(_) => 0, None => 4 };
    let d = match try_from<f64, u8>(255.0) { Some(x) => flag(x == 255u8, 8), None => 0 };
    let e = match try_from<f64, u8>(255.5) { Some(_) => 0, None => 16 };
    let f = flag(sat<f64, i8>(fneg(1e300)) == sat<Int, i8>(0 -% 128), 32);
    let g = flag(sat<f64, u32>(fdiv(0.0, 0.0)) == 0u32, 64);
    let h = flag(nearest<i64, f64>(9007199254740993i64) == 9007199254740992.0, 128);
    let i = flag(fto_bits(nearest<f64, f32>(0.1)) == 1036831949u32, 256);
    let j = flag(sat<f64, i32>(fneg(2.9)) == sat<Int, i32>(0 -% 2), 512);
    a +% b +% c +% d +% e +% f +% g +% h +% i +% j
}
//| let c = match f64::try_from(9007199254740993i64) { Some(_) => 0, None => 4 };
//| let g = flag((0.0 / 0.0).sat::<u32>() == 0, 64);
//| let h = flag(9007199254740993i64.nearest::<f64>() == 9007199254740992.0, 128);
