// corpus.md §5.W.22 R-cpu-feature-handler ❌ W-Root: a program's own handler of a feature effect, and of an effect including one
//~ ERROR W-Root @6
//~ ERROR W-Root @7
// A capability of `Avx2` is the proof that the CPU has AVX2, which only the prelude's `HasAvx2` gives, its installation asking the root's `Cpu`; a handler with no such question would let `fast` run AVX2 instructions on a CPU without them (W-Root clause 1; systems.md §18.4, decision 9461).
effect Wide : Avx2 { tail op go() -> Int; }
handler Forged for Avx2 { tail level() { X86V3 } }
handler AlsoForged for Wide { tail level() { X86V3 } tail go() { 1 } }
fn fast[t: Avx2](x: Int) -> Int { x }
fn main() -> Int { with t = Forged() { fast[t](1) } }
