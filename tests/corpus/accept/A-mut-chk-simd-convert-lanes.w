// corpus.md §5.K.194 A-mut-chk-simd-convert-lanes ✅ R-Convert: a conversion between two vectors of one lane count converts lane by lane, integer lanes to float lanes (`from`), float lanes to integer lanes (`sat`) and integer to integer (`wrap`) (decision 3886)
// Kills `check_convert`'s deleted `Ty::Simd(_, Lane::Int(it))` and `Ty::Simd(_, Lane::Float(ft))` arms of `num_arg`, either of which makes every conversion here W-Type. Lane 0: `3 · 0.5` saturates to 1; lane 1: `70000 · 0.5 = 35000` wraps to `i16` as `−30536`. Value `1 + 10 · (−30536)` = −305359 (systems.md §18.2).
//~ OUTCOME value -305359
fn main() -> Int {
    let v = simd_with_lane(simd_splat<Simd[2] i32>(3i32), 1usize, 70000i32);
    let f = from<Simd[2] i32, Simd[2] f64>(v);
    let h = fmul(f, simd_splat<Simd[2] f64>(0.5));
    let n = sat<Simd[2] f64, Simd[2] i32>(h);
    let w = wrap<Simd[2] i32, Simd[2] i16>(n);
    from<i16, Int>(simd_lane(w, 0usize)) +% from<i16, Int>(simd_lane(w, 1usize)) *% 10
}
