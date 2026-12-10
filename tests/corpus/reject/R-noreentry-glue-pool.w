// corpus.md §5.L.5 R-noreentry-glue-pool ❌ R-NoReentry: a generic function destroys its `T` with the capability supplied for its `drops` bound, and `T` is a struct whose glue hands `h.run` a closure performing on `g`
// The call instantiating `T` runs the glue with its pool (R-TypeBound clause 6, R-DropRow clause 15) and judges the pair there (decision 9930); inside `kill` the glue is out of view.
//~ ERROR R-NoReentry @13
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
struct D: destruct { x: Int } drop[h: EH, g: EH] { h.run(|| -> Unit { g.ping() }) }
fn kill<T: drops {h}>[h: EH](x: T) -> Unit { destroy x }
fn main() -> Unit {
    with h = HH(0) { kill<D>[h](D { x: 1 }) }
}
