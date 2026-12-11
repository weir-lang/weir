// corpus.md §5.W.22 A-cpu-isa-level ✅ `level()` of an `Isa` capability answers the level its holder is compiled for: a kernel takes a vector form at x86-64-v2 and up and a lane-by-lane one at the baseline, to the same value at every level
//~ OUTCOME value 24
// `below` asks `i.level()`, which the prelude's handlers answer with no clause (W-Root clause 9): natively a constant of each instance, so `Widest`'s x86-64-v3 arm runs `by_mask` alone and the baseline's `by_lanes` alone, with no test left; under the interpreter the widest level of `Widest`'s that `WEIR_CPU` names. `again` asks under an `Avx2` token, which includes `Isa`. Both forms count the lanes of `[1, 5, 9, 3]` below `k`, so the value is `2·10 + 4` at every level (systems.md §18.4 "A kernel chosen by level").
fn lanes() -> Simd[4] i64 {
    let v = simd_splat<Simd[4] i64>(1i64);
    let v = simd_with_lane(v, 1usize, 5i64);
    let v = simd_with_lane(v, 2usize, 9i64);
    simd_with_lane(v, 3usize, 3i64)
}
fn by_mask(v: Simd[4] i64, k: i64) -> Int {
    let m = simd_lt(v, simd_splat<Simd[4] i64>(k));
    let ones = simd_select(m, simd_splat<Simd[4] i64>(1i64), simd_splat<Simd[4] i64>(0i64));
    from<i64, Int>(simd_reduce_add(ones))
}
fn one(v: Simd[4] i64, j: usize, k: i64) -> Int requires j < 4 { if simd_lane(v, j) < k { 1 } else { 0 } }
fn by_lanes(v: Simd[4] i64, k: i64) -> Int {
    one(v, 0usize, k) +% one(v, 1usize, k) +% one(v, 2usize, k) +% one(v, 3usize, k)
}
fn below[i: Isa](v: Simd[4] i64, k: i64) -> Int {
    match i.level() {
        Baseline => by_lanes(v, k),
        X86V2 => by_mask(v, k),
        X86V3 => by_mask(v, k),
        X86V4 => by_mask(v, k),
    }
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
