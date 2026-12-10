// corpus.md §5.W.22 R-simd-store-operand-writes ❌ R-EntryFact: `simd_store(s, i, v)`'s index stands for its term only where the stored vector `v` writes nothing, as any argument evaluated before one that may write (hole 12441, found by spike)
// `v` sets `i` to 0 after `i` = 6 was passed: the facts after it say `i + 4 <= s.len`, the store receives 6 on eight elements. Unchecked, the `fact` monitor fires.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn main() -> i32 {
    let a = [1i32, 2i32, 3i32, 4i32, 5i32, 6i32, 7i32, 8i32];
    let m = array_view_mut(&mut a);
    let i = 6usize;
    simd_store(m, i, { i = 0usize; simd_splat<Simd[4] i32>(9i32) });
    array_get(&a, 0usize)
}
