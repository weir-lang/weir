// corpus.md §5.W.24 R-bits-carryless-signed ❌ W-Type: `carryless_mul` takes unsigned fixed-width integers or vectors of them: a signed type, a vector of signed lanes and `Int` are W-Type, since a carry-less product has no sign (decision 7421)
//~ ERROR W-Type @6
//~ ERROR W-Type @7
//~ ERROR W-Type @8
fn main() -> Int {
    let a = carryless_mul(3i64, 5i64);
    let b = carryless_mul(simd_splat<Simd[4] i32>(1i32), simd_splat<Simd[4] i32>(3i32));
    let c = carryless_mul(3, 5);
    0
}
