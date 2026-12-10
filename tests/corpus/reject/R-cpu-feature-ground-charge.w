// corpus.md §5.W.22 R-cpu-feature-ground-charge ❌ R-GroundCharge: a feature handler installed inside `within` a limit admitting no `halt`
//~ ERROR R-GroundCharge @9
// Installing `HasAvx2` asks the root's `Cpu` and halts where the CPU lacks AVX2, whatever this run's CPU answers, so the installation is charged `{halt}` where it is written, which `steady` does not admit. Unchecked, `effect-row` fires at the installation (systems.md §18.4, decision 9461).
//~ UNCHECKED violation effect-row
limit steady = ground {};
fn fast[t: Avx2](x: Int) -> Int { x }
fn main[cpu: Cpu]() -> Int {
    within steady {
        with t = HasAvx2[cpu]() { fast[t](1) }
    }
}
