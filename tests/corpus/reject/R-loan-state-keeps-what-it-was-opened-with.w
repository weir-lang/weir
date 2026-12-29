// corpus.md §5.K.208 R-loan-state-keeps-what-it-was-opened-with ❌ R-Loan, R-Store: a handler's state was opened with a loan of `y` and an op stores another: until it does, the first is held
// Found by breaking the self-hosted check: with a mutant of `enters` (entering.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Store @7
//~ ERROR R-Loan @10
//~ UNCHECKED outcome
effect K { tail op k(p: keep &Int) -> Unit; tail op get() -> Int; }
handler Hk(mut p: &Int) for K { tail k(p: &Int) { self.p = p; } tail get() { *self.p } }
fn main() -> Int {
    let x = 1; let y = 2; let z = 3;
    with h = Hk(&y) { h.k(&x); y = 9; h.get() }
}
