// corpus.md §5.L.5 R-noreentry-with-clause-closure ❌ R-NoReentry: a clause hands `h.run` a closure that performs on `g`, and the `with` supplies one instance for both
// Hole 9750 (found by generator: the round gate's fresh-seed mutation fuzzer, seed 2974912789, mutant 180623). The closure enters `g` inside `run`'s receiver loan, so the clause records `g ↦ h`, which the `with` judges (R-NoReentry clause 7). How `run` calls its callback, here through a local closure, does not matter. Vehicle (round r13000): the closure entered `g` through a `spawn_local` child that started at its spawn; it now performs on `g` itself.
//~ ERROR R-NoReentry @19
//~ UNCHECKED violation receiver-loan
effect Ys { linear op park() -> Unit; }
handler Q for Ys { linear park() cont k { resume k(()) } }
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; let c = || -> Unit { f() }; c(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
effect Go { tail op go() -> Unit; }
handler W[h: EH, g: EH] for Go {
    tail go() {
        h.run(|| -> Unit { g.ping() });
        h.run(|| -> Unit { with y = Q { y.park() } })
    }
}
fn main() -> Unit { with g = HH(0) { with w = W[g, g] { w.go() } } }
