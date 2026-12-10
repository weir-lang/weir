// corpus.md §5.L.5 R-noreentry-glue-pool-with ❌ R-NoReentry: a handler's `finally` destroys its `T` with the capability its `with` supplies for its `drops` bound, and `T` is a struct whose glue hands `h.run` a closure performing on `g`
// The `with` instantiating `T` runs the glue with that pool (R-TypeBound clause 6, R-DropRow clause 15) and judges the pair there, as a call does (decision 9930).
//~ ERROR R-NoReentry @13
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
struct D: destruct { x: Int } drop[h: EH, g: EH] { h.run(|| -> Unit { g.ping() }) }
effect Go { tail op go() -> Unit; }
handler W<T: drops {h}>[h: EH](x: T) for Go { tail go() { () } finally { let x = self.x; destroy x } }
fn main() -> Unit { with h = HH(0) { with w = W<D>[h](D { x: 1 }) { w.go() } } }
