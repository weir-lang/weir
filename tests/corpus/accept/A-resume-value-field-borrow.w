// corpus.md §5.O.2 A-resume-value-field-borrow ✅ R-Loan, R-Escape

// `once peek() cont k { resume k(self.r) }` with `r = &x`, and `peek` declaring `-> &{} Int` (its result borrows at most what the fields borrow, R-HandOut clause 6): `p = h.peek()` borrows `x`, not the state, so it may be live across `h.bump()` and outlive the `with` (value 5).
//~ OUTCOME value 5
effect Rd { once op peek() -> &{} Int; tail op bump() -> Unit; }
handler H(r: &Int, mut n: Int) for Rd { once peek() cont k { resume k(self.r) } tail bump() { self.n = self.n +% 1 } }
fn main() -> Int {
    let x = 5;
    let q = with h = H(&x, 0) { let p = h.peek(); h.bump(); p };
    *q
}
