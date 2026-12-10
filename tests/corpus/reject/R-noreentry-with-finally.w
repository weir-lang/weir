// corpus.md §5.L.5 R-noreentry-with-finally ❌ R-NoReentry: `finally` hands `h.run` a closure that performs on `g`, and the `with` supplies one instance for both
// Hole 9750 (found by generator: the round gate's fresh-seed mutation fuzzer, seed 2974912789, mutant 180623). `finally` records `g ↦ h` as a clause does (R-NoReentry clause 6), which the `with` judges (clause 7). Vehicle (round r13000): the closure handed to `h.run` entered `g` through a `spawn_local` child that started at its spawn; it now performs on `g` itself.
//~ ERROR R-NoReentry @15
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
effect Go { tail op go() -> Unit; }
handler W[h: EH, g: EH] for Go {
    tail go() { () }
    finally { h.run(|| -> Unit { g.ping() }) }
}
fn main() -> Unit { with g = HH(0) { with w = W[g, g] { w.go() } } }
