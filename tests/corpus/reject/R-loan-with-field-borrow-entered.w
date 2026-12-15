// corpus.md §5.O.4 R-loan-with-field-borrow-entered ❌ R-HandOut, R-Loan: a `with` instance whose field borrows another instance's state, an op result, is met by that instance's entry in the body
// Decision 3047 (hole, found by review during the R-Envelope simplification attempt, decision 3040). `Hold(hh.peek())` keeps a borrow of `hh`'s state in its field, and the body bumps `hh` (in `h`, through the callback `g`) before `c.p()` or `Hold`'s `finally` reads the field. The `with` instance holding the loan was no borrower that an entry met, so the base checker accepted both, unlike the same borrow bound by `let`. The instance now holds the loan until the `with` ends: R-Loan at `hh.bump()` and at `h`'s call. Unchecked, the field is read after `H.bump` ran (receiver-loan monitor).
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @14
//~ ERROR R-Loan @15
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect P { tail op p() -> Int; }
handler Hold(q: &Int) for P { tail p() { *self.q } finally { let z = *self.q; () } }
fn h[e: Rd](g: fn() -> Unit) -> Int { with c = Hold(e.peek()) { g(); c.p() } }
fn main() -> Int {
    with hh = H(1) {
        let v = with c = Hold(hh.peek()) { hh.bump(); c.p() };
        v +% h[hh](|| -> Unit { hh.bump() })
    }
}
