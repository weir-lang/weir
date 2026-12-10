// corpus.md §5.O.4 A-loan-clause-param-callback-inst-state-shared ✅ R-loan-clause-param-callback-inst-state's neighbour: the instance supplied for `e` is `shared`, so the clause's borrow of its state survives the performer's closure entering it
// Decision 3045(a). A `shared` receiver lends no exclusive loan, so `hh.bump()` inside `f` while `q` borrows `hh`'s state is admitted, and the run reads `q` after it without a violation. `H` lends `self.k`, a field it does not declare `mut`, and writes `n` (value 3 + 3 + 3): it lent its `mut` `n` and the reads saw 2, 3, 4, but `n` is a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062).
//~ EVERY value 9
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(k: Int, mut n: Int) for Rd shared { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }
effect Run { tail op run(f: fn() -> Unit) -> Int; }
handler X[e: Rd] for Run { tail run(f: fn() -> Unit) { let q = e.peek(); f(); *q } }
handler XS[e: Rd] for Run shared { tail run(f: fn() -> Unit) { let q = e.peek(); f(); *q } }
fn h[x: Run](g: fn() -> Unit) -> Int { x.run(g) }
fn main() -> Int {
    with hh = H(3, 1) {
        with x = X[hh] {
            with xs = XS[hh] {
                x.run(|| -> Unit { hh.bump() })
                +% h[x](|| -> Unit { hh.bump() })
                +% xs.run(|| -> Unit { hh.bump() })
            }
        }
    }
}
