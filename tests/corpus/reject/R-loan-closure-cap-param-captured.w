// corpus.md §5.O.4 R-loan-closure-cap-param-captured ❌ R-HandOut, R-Loan: a closure borrows its capability parameter's state and enters a capability it captured; its call supplies the instance the captured one reaches
// Decision 735's loans between a closure's own capability parameter and a capability it captures: inside the body `e` is unknown, so the pair is the call's to check, with `g` as it is there (`ClosureSig::param_loans` names the captured capability after the parameters). Found by the mutation fuzzer in 735's gate run (`WEIR_MUT_SEED=20261029`, mutant 801228 of R-loan-closure-cap-params-call, `stmt-sink > var-rename`). The unrelated `h2`, first in scope, pins that the call reads the captured capability the loan names (kills `replace == with != in Checker<'p>::check_closure_call`).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @14
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn main() -> Int {
    with h2 = H(5) {
        with h = H(1) {
            with g = G[h] {
                let f = fn[e: Rd any] || -> Int { let p = e.peek(); g.x(); *p };
                f[h]()
            }
        }
    }
}
