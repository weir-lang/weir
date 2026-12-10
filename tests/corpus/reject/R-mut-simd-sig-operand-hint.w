// corpus.md §5.K.205 R-mut-simd-sig-operand-hint ❌ W-Type, R-IntLit: an operand beside a vector `T` is expected to be that vector, so the literal `300` in `bit_and(v, 300)` is an `Int` (W-Type, and no `u8` literal out of range); a shift amount beside a `T` the built-in does not admit takes the expected result type, so `300` under `let x: u8` is out of range (R-IntLit beside the W-Type) (decision 7528)
// Kills, as of 8eeecf5d, `src/check/builtins.rs:1949:51: replace && with || in Checker<'p>::check_by_sig`, under which the vector operand's hint is the lane type (an R-IntLit @9 added) and the amount's beside a `Bool` is `Bool` (the R-IntLit @10 lost). Unchecked, `bit_and` of a scalar is ill-formed.
//~ ERROR W-Type @9
//~ ERROR R-IntLit @10
//~ ERROR W-Type @10
//~ UNCHECKED ill-formed
fn main() -> Int {
    let v = simd_splat<Simd[4] u8>(12u8);
    let a = bit_and(v, 300);
    let x: u8 = shl_proved(true, 300);
    from<u8, Int>(simd_lane(a, 1usize)) +% from<u8, Int>(x)
}
