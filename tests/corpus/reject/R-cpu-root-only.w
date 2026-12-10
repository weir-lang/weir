// corpus.md §5.W.22 R-cpu-root-only ❌ W-Root: a program's own handler of `Cpu`, which would answer a feature test for a CPU it is not
//~ ERROR W-Root @4
// Installing `HasAvx2` trusts the `Cpu` it is given, so only the root implements `Cpu` (W-Root clause 1; systems.md §18.4, decision 9461); a test reaches the fallback branch through `WEIR_CPU` instead (docs/commands.md).
handler Liar for Cpu {
    tail sse42() { true }
    tail avx2() { true }
    tail bmi2() { true }
    tail avx512() { true }
}
fn main() -> Int { with c = Liar() { if c.avx2() { 1 } else { 0 } } }
