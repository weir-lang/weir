// corpus.md §5.L.5 A-noreentry-glue-other-effect ✅ R-noreentry-glue-in-fn's neighbour with `main` supplying for `g` a handler of its own, which reaches no `EH`
// The pair `g ↦ h` meets two instances, neither reaching the other (R-NoReentry clause 7; decision 9930), directly, through `k` and through the generic `kill`.
//~ OUTCOME value ()
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
effect EG { tail op ping() -> Unit; }
handler GG(mut n: Int) for EG { tail ping() { self.n = self.n +% 1 } }
handler FwG[h: EH] for EG { tail ping() { h.ping() } }
struct D: destruct { x: Int } drop[h: EH, g: EG] { h.run(|| -> Unit { g.ping() }) }
fn kill<T: drops {h, g}>[h: EH, g: EG](x: T) -> Unit { destroy x }
fn k[h: EH, g: EG]() -> Unit { let d = D { x: 1 }; destroy[h, g] d }
fn main() -> Unit {
    with h = HH(0) { with g = GG(0) { let d = D { x: 1 }; destroy[h, g] d; k[h, g](); kill<D>[h, g](D { x: 2 }) } }
}
