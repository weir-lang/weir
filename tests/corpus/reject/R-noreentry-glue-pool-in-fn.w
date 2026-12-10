// corpus.md §5.L.5 R-noreentry-glue-pool-in-fn ❌ R-NoReentry: R-noreentry-glue-pool reached through a function over its own capability parameters, `main` supplying for `g` a handler over `h`
// At the call of `kill` inside `outer` the pair names `outer`'s two parameters, which only its caller tells apart: `outer` records it (R-NoReentry clause 7), and `main`'s call judges it (decision 9930).
//~ ERROR R-NoReentry @17
//~ UNCHECKED violation receiver-loan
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
fn outer[h: EH, g: EG]() -> Unit { kill<D>[h, g](D { x: 1 }) }
fn main() -> Unit {
    with h = HH(0) { with g = FwG[h] { outer[h, g]() } }
}
