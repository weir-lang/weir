// corpus.md §5.O.5 A-migrate-self-borrow-inst-io-local ✅ R-migrate-self-borrow-inst-io under a `LocalExecutor`, which never migrates: the `self_held` fact's cause does not hold at the `with` (R-With clause 4, decision 334)
// The clause holds `self.r`, a borrow of the non-portable `a`, across `io.readable()`; the task stays on its thread. Default path: value 1 (the executor may also cancel the task: halt).
//~ OUTCOME value 1
struct A: forget affine { v: Int }
effect X { once op x() -> Int; }
handler G[io: Io](r: &Int) for X shared { once x() cont k { let y = self.r; io.readable() on_abort { cancel k }; resume k(*y) } }
fn main() -> Int {
    let a = A { v: 1 };
    with io = LocalExecutor { with g = G[io](&a.v) { g.x() } }
}
