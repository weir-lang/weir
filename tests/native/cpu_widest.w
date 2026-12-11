// `Widest` natively (`cpu.rs`, systems.md §18.4 "Dispatch without a `Cpu`"): `count` installs it
// with no `Cpu`, so `below`, which takes `i: Isa`, has an instance for x86-64-v3, one for
// x86-64-v2 and one for the baseline, and the installation picks one by the runtime's detection.
fn lanes() -> Simd[4] i64 {
    let v = simd_splat<Simd[4] i64>(1i64);
    let v = simd_with_lane(v, 1usize, 5i64);
    let v = simd_with_lane(v, 2usize, 9i64);
    simd_with_lane(v, 3usize, 3i64)
}
fn below[i: Isa](v: Simd[4] i64, k: i64) -> Int {
    let m = simd_lt(v, simd_splat<Simd[4] i64>(k));
    let ones = simd_select(m, simd_splat<Simd[4] i64>(1i64), simd_splat<Simd[4] i64>(0i64));
    from<i64, Int>(simd_reduce_add(ones))
}
fn count(k: i64) -> Int { with i = Widest() { below[i](lanes(), k) } }
fn main() -> Int { count(4i64) *% 10 +% count(10i64) }
