// corpus.md §5.L.5 A-noreentry-glue-quiet ✅ R-noreentry-glue-same-instance's neighbour whose glue enters `g` after `h.run` returns
// The closure handed to `h.run` enters nothing, so the glue records no pair, and one instance for both parameters is sound (decision 9930).
//~ OUTCOME value ()
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
struct D: destruct { x: Int } drop[h: EH, g: EH] { h.run(|| -> Unit { () }); g.ping() }
fn kill<T: drops {h}>[h: EH](x: T) -> Unit { destroy x }
fn main() -> Unit {
    with h = HH(0) { let d = D { x: 1 }; destroy[h, h] d; kill<D>[h](D { x: 2 }) }
}
