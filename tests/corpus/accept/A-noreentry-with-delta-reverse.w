// corpus.md §5.L.5 A-noreentry-with-delta-reverse ✅ R-noreentry-with-delta's neighbour with the `with` supplying for `h` a handler over the instance supplied for `g`
// The instance supplied for `g` does not reach `Fw`, the one supplied for `h`: `Fw`'s clause runs the closure entering `g` while holding no loan of `g` (R-NoReentry clause 7; decision 9750).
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
fn main() -> Unit { with g = HH(0) { with h = Fw[g] { with w = W[h, g] { w.go() } } } }
