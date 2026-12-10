// corpus.md §5.W.22 A-cpu-feature-tokens-combine ✅ feature capabilities nest and combine: a function taking `[a: Avx2, b: Bmi2]` is called inside both installations, an `Avx512` token serves an `Avx2` parameter, and a feature function calls another with its token
// `Avx512` includes `Avx2`, which includes `Sse42` (W-Cap clause 7), so `wide`'s `w` is handed to `both` as its `Avx2`. `tail` asks for AVX-512 inside the AVX2 installation, given the root's `Cpu` beside the tokens. Every branch computes `3 + 4 + 5`, whichever features the CPU has (systems.md §18.4, decision 9461).
//~ OUTCOME value 12
fn plus[s: Sse42](x: Int) -> Int { x +% 1 }
fn both[a: Avx2, b: Bmi2](x: Int) -> Int { plus[a](x) +% 1 }
fn wide[w: Avx512, b: Bmi2](x: Int) -> Int { both[w, b](x) +% 1 }
fn tail[cpu: Cpu, a: Avx2, b: Bmi2](x: Int) -> Int {
    if cpu.avx512() {
        with w = HasAvx512[cpu]() { wide[w, b](x) }
    } else {
        both[a, b](x) +% 1
    }
}
fn main[cpu: Cpu]() -> Int {
    if cpu.avx2() {
        if cpu.bmi2() {
            with a = HasAvx2[cpu]() {
                with b = HasBmi2[cpu]() {
                    let x = both[a, b](1);
                    x +% plus[a](3) +% tail[cpu, a, b](2)
                }
            }
        } else {
            12
        }
    } else {
        12
    }
}
