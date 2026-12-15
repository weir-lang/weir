// corpus.md §5.L.5 R-loan-glue-pool-same-instance ❌ R-HandOut, R-Loan: a generic function destroys its `T`, a struct whose glue holds a borrow of `h`'s state across `g.ping()`, with one instance supplied for its `drops` bound
// The glue's loan record over its two parameters (R-Loan clause 12) is judged at the call instantiating `T`, with the capabilities R-DropRow clause 15 gives it, as at a `destroy` (decision 9930); the base dropped it there.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect EH { tail op ping() -> Unit; tail op getm() -> &mut Int; }
handler HH(mut n: Int) for EH {
    tail ping() { self.n = self.n +% 10 }
    tail getm() { &mut self.n }
}
struct D: destruct { x: Int } drop[h: EH, g: EH] { let q = h.getm(); g.ping(); *q = 3 }
fn kill<T: drops {h}>[h: EH](x: T) -> Unit { destroy x }
fn main() -> Unit { with h = HH(0) { kill<D>[h](D { x: 1 }) } }
