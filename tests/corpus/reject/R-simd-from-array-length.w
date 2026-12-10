// corpus.md §5.W.22 R-simd-from-array-length ❌ W-Type: `simd_from_array(a)` takes an `Array[n] T` whose `Simd[n] T` is a vector type, `T` a lane type and `n` a lane count: three elements, 32 `u64`s (256 bytes), `Bool` elements and a non-array are W-Type, as is `simd_to_array` of a non-vector (decision 7422)
//~ ERROR W-Type @9
//~ ERROR W-Type @10
//~ ERROR W-Type @11
//~ ERROR W-Type @12
//~ ERROR W-Type @13
fn main() -> Int {
    let wide = array_repeat(1u64, 32);
    let a = simd_from_array([1u8, 2u8, 3u8]);
    let b = simd_from_array(wide);
    let c = simd_from_array([true, false]);
    let d = simd_from_array(7u8);
    let e = simd_to_array(7u8);
    0
}
