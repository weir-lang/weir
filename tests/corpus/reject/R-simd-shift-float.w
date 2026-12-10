// corpus.md §5.W.22 R-simd-shift-float ❌ W-Type: `shl_proved` and `shr[p]` shift integer lanes only, so a float vector is refused, with one amount or one per lane
//~ ERROR W-Type @7
//~ ERROR W-Type @8
// Static only (decision 7424).
fn main[p: Panic]() -> Int {
    let v = simd_splat<Simd[4] f32>(1.0f32);
    let a = shl_proved(v, 1.0f32);
    let b = shr[p](v, v);
    0
}
