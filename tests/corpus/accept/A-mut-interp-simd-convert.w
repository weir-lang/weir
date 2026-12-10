// corpus.md §5.K.194 A-mut-interp-simd-convert ✅ R-Convert clause 6: `from`, `try_from` lane by lane between `Simd`s of one `N`, integer to integer, integer to float and float to integer; a `try_from` whose lanes all fit is `Some` of the vector, one that does not `None` (decision 3886)
// Bits: `from<Simd[2] i8, Simd[2] i16>` of `[100, 7]` sums to 107 (1); to `Simd[2] f64` sums to 107.0 (2); `try_from` of that back to `Simd[2] i8` is `Some`, summing to 107 (4); `try_from<Simd[2] i16, Simd[2] u8>` of `[300, 300]` is `None` (8). Value 15. (kills `src/interp/arith.rs:215:13` and `216:13`, the `Simd` endpoints of `convert_op`, and `252:17`, its vector `try_from` arm, as of 5b904ecd)
//~ OUTCOME value 15
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let v = simd_with_lane(simd_splat<Simd[2] i8>(100i8), 1usize, 7i8);
    let a = flag(simd_reduce_add(from<Simd[2] i8, Simd[2] i16>(v)) == 107i16, 1);
    let f = from<Simd[2] i8, Simd[2] f64>(v);
    let b = flag(simd_reduce_add(f) == 107.0, 2);
    let c = match try_from<Simd[2] f64, Simd[2] i8>(f) { Some(x) => flag(simd_reduce_add(x) == 107i8, 4), None => 0 };
    let d = match try_from<Simd[2] i16, Simd[2] u8>(simd_splat<Simd[2] i16>(300i16)) { Some(_) => 0, None => 8 };
    a +% b +% c +% d
}
