// corpus.md §5.W.22 R-cpu-feature-main ❌ W-Root: `main` takes an `Avx2` capability, which the root does not supply
//~ ERROR W-Root @4
// The root supplies `Cpu`, never a feature: whether the CPU has one is a question the program asks, `HasAvx2[cpu]()` halting where the answer is no (systems.md §18.4, decision 9461).
fn main[t: Avx2]() -> Int { 1 }
