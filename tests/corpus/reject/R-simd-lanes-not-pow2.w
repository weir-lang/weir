// corpus.md §5.W.22 R-simd-lanes-not-pow2 ❌ W-Type: a lane count is a power of two and a vector at most 64 bytes: `Simd[3] i32` and `Simd[16] f64`
//~ ERROR W-Type @6
//~ ERROR W-Type @7
// Static only (systems.md §18, design decision 71).
fn main() -> Int {
    let x = simd_splat<Simd[3] i32>(1i32);
    let y: Simd[16] f64 = simd_splat<Simd[16] f64>(1.0);
    0
}
