// corpus.md §5.K.194 R-mut-chk-to-bits-vector ❌ W-Type: `fto_bits` takes a scalar float; the bits of a vector are not a scalar's, so `fto_bits` of a `Simd[2] f64` is rejected (decision 3886)
// Kills `check_float_op`'s guard `op != FloatOp::ToBits` replaced with `true`, which typed `fto_bits` of a vector as that vector. Static only (systems.md §18.2).
//~ ERROR W-Type @5
fn main() -> Int {
    let b = fto_bits(simd_splat<Simd[2] f64>(1.0));
    0
}
