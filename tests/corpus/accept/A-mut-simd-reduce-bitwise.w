// corpus.md §5.K.194 A-mut-simd-reduce-bitwise ✅ integer `simd_reduce_min`, `_max`, `_and`, `_or`, `_xor` of `[15, 14, 7, 13]` are 7, 15, 4, 15, 11, and a float `simd_reduce_max` of `[1.5, 2.5]` is 2.5 (decision 3886)
// Kills `simd_op`'s mutants deleting the integer `ReduceMin`, `ReduceMax`, `ReduceAnd`, `ReduceOr` arms (each becomes xor, 11), swapping the `&`, `|`, `^` of the and/or/xor reductions for one another, and deleting the float `ReduceMax` arm (ill-formed).
//~ OUTCOME value 51115041507
//~ EVERY value 51115041507
fn main() -> Int {
    let v = simd_splat<Simd[4] i32>(15i32);
    let v = simd_with_lane(simd_with_lane(simd_with_lane(v, 1usize, 14i32), 2usize, 7i32), 3usize, 13i32);
    let mn = from<i32, Int>(simd_reduce_min(v));
    let mx = from<i32, Int>(simd_reduce_max(v));
    let an = from<i32, Int>(simd_reduce_and(v));
    let or = from<i32, Int>(simd_reduce_or(v));
    let xo = from<i32, Int>(simd_reduce_xor(v));
    let f = simd_with_lane(simd_splat<Simd[2] f64>(1.5), 1usize, 2.5);
    let fm = sat<f64, Int>(fmul(simd_reduce_max(f), 2.0));
    mn +% mx *% 100 +% an *% 10000 +% or *% 1000000 +% xo *% 100000000 +% fm *% 10000000000
}
