// corpus.md §5.W.22 R-simd-lane-operand-writes ❌ R-EntryFact: `simd_with_lane(v, k, x)`'s lane index stands for its term only where the new lane's value `x` writes nothing, as any argument evaluated before one that may write (hole 12441, found by spike)
// `x` sets `k` to 1 after `k` = 9 was passed: the facts after it say `k < 4`, the built-in receives 9. Unchecked, the `fact` monitor fires.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn main() -> Int {
    let v = simd_splat<Simd[4] u32>(0u32);
    let k = 9usize;
    from<u32, Int>(simd_lane(
        simd_with_lane(v, k, { k = 1usize; 5u32 }),
        0usize,
    ))
}
