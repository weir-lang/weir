// corpus.md §5.L.5 A-noreentry-with-same-instance-quiet ✅ R-noreentry-with-same-instance's neighbour: the closure handed to `h.run` enters nothing, and the clause performs on `g` after it
// The `with` supplies one instance for both, but the clause records no `g ↦ h` (R-NoReentry clause 6; decision 9750); `run` calls its callback through a local closure.
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; let c = || -> Unit { f() }; c(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
effect Go { tail op go() -> Unit; }
handler W[h: EH, g: EH] for Go { tail go() { h.run(|| -> Unit { () }); g.ping() } }
fn main() -> Unit { with g = HH(0) { with w = W[g, g] { w.go() } } }
