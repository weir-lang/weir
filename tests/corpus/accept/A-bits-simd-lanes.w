// corpus.md §5.W.24 A-bits-simd-lanes ✅ W-Type: the `Bits` built-ins take `Simd[n]` of integers lane by lane, as the other scalar integer built-ins do; `mask_count` counts a mask's set lanes as a `usize` (decision 3882)
// Lanes `[2^31 + 1, 2^31 + 1, 0, 2^31 + 1]` of `u32`: lane counts sum to 6, leading zeros to 32, a rotation by 1 maps `2^31 + 1` to 3 (xor of the lanes 3), byte swaps xor to `2^24 + 128`; the zero mask counts 1 lane and the all-equal mask 4. `6 + 32 + 3 + (2^24 + 128) + 1 + 4 = 16777390`, in the interpreter and natively.
//~ OUTCOME value 16777390
//~ EVERY value 16777390
fn main() -> Int {
    let v = simd_splat<Simd[4] u32>(2147483649u32);
    let v = simd_with_lane(v, 2usize, 0u32);
    let ones = simd_reduce_add(count_ones(v));
    let lead = simd_reduce_add(leading_zeros(v));
    let rot = simd_reduce_xor(rotate_left(v, simd_splat<Simd[4] u32>(1u32)));
    let swapped = simd_reduce_xor(swap_bytes(v));
    let zeros = mask_count(simd_eq(v, simd_splat<Simd[4] u32>(0u32)));
    let all = mask_count(simd_eq(v, v));
    from<u32, Int>(ones +% lead +% rot +% swapped) +% wrap<usize, Int>(zeros +% all)
}
