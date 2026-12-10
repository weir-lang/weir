// CPU features natively (`cpu.rs`, systems.md §18.4): one dispatch at the top over a program's
// handler holding the token, so `run` has an instance with AVX2 (given `Wide[t]`) and one
// without (given `Narrow`); the value's last digit names the branch taken (1 for AVX2).
effect Count { tail op below(v: Simd[4] i64, k: i64) -> i64; }
fn tally(v: Simd[4] i64, k: i64) -> i64 {
    let m = simd_lt(v, simd_splat<Simd[4] i64>(k));
    simd_reduce_add(simd_select(m, simd_splat<Simd[4] i64>(1i64), simd_splat<Simd[4] i64>(0i64)))
}
handler Wide[t: Avx2] for Count { tail below(v: Simd[4] i64, k: i64) { tally(v, k) } }
handler Narrow for Count { tail below(v: Simd[4] i64, k: i64) { tally(v, k) } }
fn run[c: Count](v: Simd[4] i64, k: i64) -> Int { from<i64, Int>(c.below(v, k)) }
fn lanes() -> Simd[4] i64 {
    let v = simd_splat<Simd[4] i64>(1i64);
    let v = simd_with_lane(v, 1usize, 5i64);
    let v = simd_with_lane(v, 2usize, 9i64);
    simd_with_lane(v, 3usize, 3i64)
}
fn main[cpu: Cpu]() -> Int {
    if cpu.avx2() {
        with t = HasAvx2[cpu]() { with c = Wide[t]() { run[c](lanes(), 4i64) *% 10 +% 1 } }
    } else {
        with c = Narrow() { run[c](lanes(), 4i64) *% 10 }
    }
}
