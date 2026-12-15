// corpus.md §5.O.4 A-loan-clause-param-callback-inst-state-read ✅ R-loan-clause-param-callback-inst-state's neighbour: the clause copies the borrowed value before calling `f` and borrows again after it
// Decision 3045. No borrow of `e`'s state is live across `f()`, so the performer's closure may enter `hh`.
//~ EVERY value 5
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect Run { tail op run(f: fn() -> Unit) -> Int; }
handler Y[e: Rd] for Run { tail run(f: fn() -> Unit) { let q = e.peek(); let v = *q; f(); let r = e.peek(); v +% *r } }
handler YS[e: Rd] for Run shared { tail run(f: fn() -> Unit) { let q = e.peek(); let v = *q; f(); v } }
fn h[x: Run](g: fn() -> Unit) -> Int { x.run(g) }
fn main() -> Int {
    with hh = H(1, 0) {
        with y = Y[hh] {
            with ys = YS[hh] {
                y.run(|| -> Unit { hh.bump() })
                +% h[y](|| -> Unit { hh.bump() })
                +% ys.run(|| -> Unit { hh.bump() })
            }
        }
    }
}
