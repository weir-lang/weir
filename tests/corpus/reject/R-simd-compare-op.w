// corpus.md §5.W.22 R-simd-compare-op ❌ W-Type: a comparison operator on vectors has no `Bool` to give: `simd_lt` gives a `Mask`
//~ ERROR W-Type @7
// Static only (systems.md §18, design decision 71).
fn main() -> Int {
    let v = simd_splat<Simd[4] i32>(1i32);
    if
    v < v { 1 } else { 0 }
}
