// An instance compiled with `Avx512` folds a `Cpu` query of it to `true` (`Isa::with_cpu_features`,
// then `Isa::cpu_features`): on the x86-64 baseline, `q`'s `cpu.avx512()` reads no runtime word,
// while `main`'s, compiled without it, does.
// Replaces tests/native/cpu.rs `an_avx512_instance_folds_its_own_query`.
fn q[w: Avx512, cpu: Cpu]() -> Bool { cpu.avx512() }
fn main[cpu: Cpu]() -> Int {
if cpu.avx512() { with w = HasAvx512[cpu]() { if q[w, cpu]() { 1 } else { 2 } } } else { 0 }
}
