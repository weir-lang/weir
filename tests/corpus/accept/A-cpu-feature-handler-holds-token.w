// corpus.md §5.W.22 A-cpu-feature-handler-holds-token ✅ a program's handler takes an `Avx2` token in its Δ_inst and never names it: the dispatch is hoisted to one test, and every function reached through the handler is given the token's instructions
// `Wide[t: Avx2]` and `Narrow` both implement `Count`; `Wide`'s clause never names `t`, which R-UnusedCap counts as needed (clause 3): natively every instance given a `Wide` instance is compiled with AVX2 (systems.md §18.4 "An instance holds what its capabilities hold"). `run` is written once; `main` tests the CPU once. Both handlers count `[1, 5, 9, 3]` below 4 and below 10, so the value is `2·10 + 4` either way (decision 9461).
//~ OUTCOME value 24
effect Count { tail op below(k: i64) -> Int; }
fn lanes() -> Simd[4] i64 {
    let v = simd_splat<Simd[4] i64>(1i64);
    let v = simd_with_lane(v, 1usize, 5i64);
    let v = simd_with_lane(v, 2usize, 9i64);
    simd_with_lane(v, 3usize, 3i64)
}
fn count_lanes(k: i64) -> Int {
    let m = simd_lt(lanes(), simd_splat<Simd[4] i64>(k));
    let ones = simd_select(m, simd_splat<Simd[4] i64>(1i64), simd_splat<Simd[4] i64>(0i64));
    from<i64, Int>(simd_reduce_add(ones))
}
handler Wide[t: Avx2] for Count { tail below(k: i64) { count_lanes(k) } }
handler Narrow for Count { tail below(k: i64) { count_lanes(k) } }
fn run[c: Count]() -> Int { c.below(4i64) *% 10 +% c.below(10i64) }
fn main[cpu: Cpu]() -> Int {
    if cpu.avx2() {
        with t = HasAvx2[cpu]() { with c = Wide[t]() { run[c]() } }
    } else {
        with c = Narrow() { run[c]() }
    }
}
