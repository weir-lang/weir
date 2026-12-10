// corpus.md §5.W.22 A-cpu-feature-dispatch ✅ a feature test dispatches: where the root's `Cpu` answers `avx2`, `HasAvx2` installs `t: Avx2` and the vector count runs with the token; elsewhere the scalar count runs, to the same value
// `count_fast` takes `t: Avx2` and never names it in an op: its feature capability selects the instructions it is compiled with, which R-UnusedCap counts as needed (clause 3). It hands the token on as an `Sse42`, which `Avx2` includes. Both branches count the lanes of `[1, 5, 9, 3]` below `k`: 2 below 4, 4 below 10, so the value is `2·10 + 4` whichever runs (`WEIR_CPU=none` takes the scalar one, tests/cli; systems.md §18.4, decision 9461).
//~ OUTCOME value 24
fn lanes() -> Simd[4] i64 {
    let v = simd_splat<Simd[4] i64>(1i64);
    let v = simd_with_lane(v, 1usize, 5i64);
    let v = simd_with_lane(v, 2usize, 9i64);
    simd_with_lane(v, 3usize, 3i64)
}
fn below[s: Sse42](v: Simd[4] i64, k: i64) -> Int {
    let m = simd_lt(v, simd_splat<Simd[4] i64>(k));
    let ones = simd_select(m, simd_splat<Simd[4] i64>(1i64), simd_splat<Simd[4] i64>(0i64));
    from<i64, Int>(simd_reduce_add(ones))
}
fn count_fast[t: Avx2](k: i64) -> Int { below[t](lanes(), k) }
fn one(x: i64, k: i64) -> Int { if x < k { 1 } else { 0 } }
fn count_slow(k: i64) -> Int { one(1i64, k) +% one(5i64, k) +% one(9i64, k) +% one(3i64, k) }
fn count[cpu: Cpu](k: i64) -> Int {
    if cpu.avx2() {
        with t = HasAvx2[cpu]() { count_fast[t](k) }
    } else {
        count_slow(k)
    }
}
fn main[cpu: Cpu]() -> Int { count[cpu](4i64) *% 10 +% count[cpu](10i64) }
