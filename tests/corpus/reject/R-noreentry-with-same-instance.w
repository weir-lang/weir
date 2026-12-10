// corpus.md §5.L.5 R-noreentry-with-same-instance ❌ R-NoReentry: a clause hands `h.run` a closure performing on `g`, and the `with` supplies one instance for both
// Hole 9750 (found by generator: the round gate's fresh-seed mutation fuzzer, seed 2974912789, mutant 180623). The clause records `g ↦ h` over its Δ_inst (R-NoReentry clause 6); its `with` is the caller that judges the record against the instances it supplies, as a call judges a function's (clause 7).
//~ ERROR R-NoReentry @12
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
effect Go { tail op go() -> Unit; }
handler W[h: EH, g: EH] for Go { tail go() { h.run(|| -> Unit { g.ping() }) } }
fn main() -> Unit { with g = HH(0) { with w = W[g, g] { w.go() } } }
