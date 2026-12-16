// corpus.md §5.W.22 R-simd-from-bytes-length ❌ W-Type: `simd_from_array(b)` of a `Array[n] u8` is the `Simd[n] u8` only where that is a vector type, `n` a lane count of at most 64 bytes: 24 bytes and 128 bytes are W-Type, as is a borrow of 16 bytes, which is no `Array[n] u8` value (decision 7493)
//~ ERROR W-Type @9
//~ ERROR W-Type @10
//~ ERROR W-Type @11
fn main() -> Int {
    let odd = array_repeat(0u8, 24usize);
    let wide = array_repeat(0u8, 128usize);
    let table = array_repeat(0u8, 16usize);
    let a = simd_from_array(odd);
    let b = simd_from_array(wide);
    let c = simd_from_array(&table);
    0
}
