// corpus.md §5.W.22 R-cpu-feature-wrong-cap ❌ W-Cap: a feature function called with the root's `Cpu` in place of its `Avx2` token
//~ ERROR W-Cap @5
// A capability of `Avx2` is the proof that the CPU has AVX2, which only `HasAvx2`'s installation gives (W-Root clause 1); `Cpu` is not `Avx2`, so the call supplies no capability of the effect the parameter names (systems.md §18.4, decision 9461).
fn fast[t: Avx2](x: Int) -> Int { x }
fn main[cpu: Cpu]() -> Int { fast[cpu](1) }
