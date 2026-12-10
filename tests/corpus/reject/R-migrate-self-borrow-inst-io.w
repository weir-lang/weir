// corpus.md §5.O.5 R-migrate-self-borrow-inst-io ❌ R-Migrate
// A `once` clause holds `self.r`, a borrow of the non-portable `a`, across `io.readable()` on its Δ_inst capability `io`. `G`'s published facts say its clauses hold what the fields borrow across a migration if the `io` supplied migrates (`self_held`, a fact of parameter 0); the `with` supplies `WorkStealing`, so it checks the fields' storage as a call checks a callee's borrow parameter: R-Migrate at the `with` (decision 334). Neighbour: A-migrate-self-borrow-inst-io-local. Migration monitor.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { once op x() -> Int; }
handler G[io: Io](r: &Int) for X shared { once x() cont k { let y = self.r; io.readable() on_abort { cancel k }; resume k(*y) } }
fn main() -> Int {
    let a = A { v: 1 };
    with io = WorkStealing { with g = G[io](&a.v) { g.x() } }
}
