// corpus.md §5.L.5 R-noreentry-with-handler-over ❌ R-NoReentry: a clause hands `h.run` a closure performing on a handler it installs over `g`, and the `with` supplies one instance for both
// Hole 9750 (found by generator: the round gate's fresh-seed mutation fuzzer, seed 2974912789, mutant 180623). Entering `w = Fw[g]` enters `g`, so the clause records `g ↦ h` (R-NoReentry clause 6), which the `with` judges (clause 7); `run` hands its callback to a helper that calls it.
//~ ERROR R-NoReentry @17
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; call[](f); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
handler Fw[h: EH] for EH {
    tail run(f: fn() -> Unit) { h.ping(); f() }
    tail ping() { h.ping() }
}
fn call(f: fn() -> Unit) -> Unit { f() }
effect Go { tail op go() -> Unit; }
handler W[h: EH, g: EH] for Go { tail go() { with w = Fw[g] { h.run(|| -> Unit { w.ping() }) } } }
fn main() -> Unit { with g = HH(0) { with w = W[g, g] { w.go() } } }
