// corpus.md §5.S R-loan-declared-result-state-kernel ❌ R-Loan: `peek` returns its argument, but its declaration lets any handler with an `Int` field lend its state, so `bump` may not run while `p` is held
// What an op result borrows of the instance is read from the declaration (`declared_result`, R-HandOut clause 4, decision 647), never from the clause body: `H`'s field `n: Int` is a place a `&Int` may point at, so `p` holds a loan of `H`'s state and `h.bump()` enters the instance (R-Loan). Inside Kernel W: `KW.check` reads the same declaration (`declaredResult`). Static only: the clause in fact lends `y`.
//~ ERROR R-Loan @8
effect Rd { tail op peek(x: &Int) -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd {
    tail peek(x: &Int) { x } tail bump() { self.n = self.n +% 1 }
}
fn main() -> Int { let y = 5; with h = H(1) { let p = h.peek(&y); h.bump(); *p } }
