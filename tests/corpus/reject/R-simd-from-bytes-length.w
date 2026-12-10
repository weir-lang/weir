// corpus.md §5.W.22 R-simd-from-bytes-length ❌ W-Type: `simd_from_array(b)` of a `Bytes[n]` is the `Simd[n] u8` only where that is a vector type, `n` a lane count of at most 64 bytes: 24 bytes and 128 bytes are W-Type, as is a borrow of 16 bytes, which is no `Bytes[n]` value (decision 7493)
//~ ERROR W-Type @9
//~ ERROR W-Type @10
//~ ERROR W-Type @11
fn main() -> Int {
    let odd = bytes_new(24usize);
    let wide = bytes_new(128usize);
    let table = bytes_new(16usize);
    let a = simd_from_array(odd);
    let b = simd_from_array(wide);
    let c = simd_from_array(&table);
    0
}
