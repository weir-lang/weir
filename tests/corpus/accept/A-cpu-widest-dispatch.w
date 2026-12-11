// corpus.md §5.W.22 A-cpu-widest-dispatch ✅ `Widest` supplies `Isa` with no `Cpu`: a function taking `i: Isa` runs under it, and under an `Avx2` token, which includes `Isa`, to the same value
// `below` takes `i: Isa` and never names it: the capability selects the instructions its instances are compiled with, which R-UnusedCap counts as needed (clause 3). `count` has no capability: installing `Widest` asks no `Cpu` and never halts, and natively `below` has an instance for each level `Widest` tries and one for the baseline, the installation picking by what the runtime detected. `again` hands `below` an `Avx2` token where the root's `Cpu` has one. Two lanes of `[1, 5, 9, 3]` are below 4 and four below 10, so the value is `2·10 + 4` at every `WEIR_CPU` (systems.md §18.4 "Dispatch without a `Cpu`", decision 14070).
//~ OUTCOME value 24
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
fn again[cpu: Cpu](k: i64) -> Int {
    if cpu.avx2() {
        with t = HasAvx2[cpu]() { below[t](lanes(), k) }
    } else {
        count(k)
    }
}
fn main[cpu: Cpu]() -> Int { count(4i64) *% 10 +% again[cpu](10i64) }
