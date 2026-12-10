// corpus.md §5.L.5 R-noreentry-with-delta ❌ R-NoReentry: a clause hands `h.run` a closure performing on `g`, and the `with` supplies for `g` a handler over the instance supplied for `h`
// Hole 9750 (found by generator: the round gate's fresh-seed mutation fuzzer, seed 2974912789, mutant 180623). The instance supplied for `g` reaches the one supplied for `h` through its Δ_inst (R-NoReentry clause 7).
//~ ERROR R-NoReentry @16
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
handler Fw[h: EH] for EH {
    tail run(f: fn() -> Unit) { h.ping(); f() }
    tail ping() { h.ping() }
}
effect Go { tail op go() -> Unit; }
handler W[h: EH, g: EH] for Go { tail go() { h.run(|| -> Unit { g.ping() }) } }
fn main() -> Unit { with h = HH(0) { with g = Fw[h] { with w = W[h, g] { w.go() } } } }
