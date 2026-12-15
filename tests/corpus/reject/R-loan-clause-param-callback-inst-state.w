// corpus.md §5.O.4 R-loan-clause-param-callback-inst-state ❌ R-HandOut, R-Bound: a clause holds a borrow of its Δ_inst's state across a call of its `fn` parameter, and the `with` supplies an exclusive instance for it
// Decision 3045(a) (hole, found by review during the R-Envelope simplification attempt, decision 3040). `X`'s clause borrows `e`'s state and calls `f`, and the performer's closure bumps `hh`, the instance supplied for `e`, before the clause reads the borrow. The clause recorded the loan as one across a callback that no perform checked, so the base checker accepted it, directly, through `h` and on a `shared` receiver. The clause cannot see the closure, so the loan now asks its Δ_inst capability for `e: shared`, and the `with`s installing `X` and `XS` over the exclusive `hh` are R-Bound. Unchecked, the borrow is read after `H.bump` ran (receiver-loan monitor).
//~ ERROR R-HandOut @8
//~ ERROR R-Bound @15
//~ ERROR R-Bound @16
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect Run { tail op run(f: fn() -> Unit) -> Int; }
handler X[e: Rd] for Run { tail run(f: fn() -> Unit) { let q = e.peek(); f(); *q } }
handler XS[e: Rd] for Run shared { tail run(f: fn() -> Unit) { let q = e.peek(); f(); *q } }
fn h[x: Run](g: fn() -> Unit) -> Int { x.run(g) }
fn main() -> Int {
    with hh = H(1) {
        with x = X[hh] {
            with xs = XS[hh] {
                x.run(|| -> Unit { hh.bump() })
                +% h[x](|| -> Unit { hh.bump() })
                +% xs.run(|| -> Unit { hh.bump() })
            }
        }
    }
}
