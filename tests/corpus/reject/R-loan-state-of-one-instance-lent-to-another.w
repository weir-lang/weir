// corpus.md §5.K.208 R-loan-state-of-one-instance-lent-to-another ❌ R-Loan, R-HandOut: `g`'s state is what `h.get()` lent, and `h.peek()` reads `h`'s state while `g` stands; both clauses hand out `mut` state besides (R-HandOut)
// Found by breaking the self-hosted check: with a mutant of `state` (entering.weir) it told otherwise, and no other case showed it.
//~ ERROR R-HandOut @9
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @14
//~ UNCHECKED outcome
effect Rd { tail op peek() -> &&mut Int; tail op get() -> &mut Int; }
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) { with g = S(h.get()) { let p = h.peek(); 0 } }
}
