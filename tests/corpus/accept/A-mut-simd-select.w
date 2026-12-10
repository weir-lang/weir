// corpus.md §5.K.194 A-mut-simd-select ✅ `simd_select` takes lane `k` from its first vector where the mask is set and from its second elsewhere: mask `[1, 5] < 3`, `[10, 20]` over `[30, 40]` is `[10, 40]` (decision 3886)
// Kills `simd_op`'s mutants replacing `simd_select`'s operand-agreement test `lane != lb` or `xs.len() != ys.len()` with `==`: every well-typed select then is ill-formed.
//~ OUTCOME value 50
//~ EVERY value 50
fn main() -> Int {
    let k = simd_with_lane(simd_splat<Simd[2] i32>(1i32), 1usize, 5i32);
    let m = simd_lt(k, simd_splat<Simd[2] i32>(3i32));
    let a = simd_with_lane(simd_splat<Simd[2] i32>(10i32), 1usize, 20i32);
    let b = simd_with_lane(simd_splat<Simd[2] i32>(30i32), 1usize, 40i32);
    from<i32, Int>(simd_reduce_add(simd_select(m, a, b)))
}
