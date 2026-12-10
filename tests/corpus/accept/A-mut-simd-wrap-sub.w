// corpus.md §5.K.194 A-mut-simd-wrap-sub ✅ `-%` on two `Simd[2] i32` subtracts lane by lane: `[7, 7] -% [3, 3]` is `[4, 4]` (decision 3886)
// Kills `simd_wrap`'s mutants deleting the `WrapSub` arm (a product, 21) and replacing its `-` with `+` (10) or `/` (2).
//~ OUTCOME value 8
//~ EVERY value 8
fn main() -> Int {
    let d = simd_splat<Simd[2] i32>(7i32) -% simd_splat<Simd[2] i32>(3i32);
    from<i32, Int>(simd_reduce_add(d))
}
