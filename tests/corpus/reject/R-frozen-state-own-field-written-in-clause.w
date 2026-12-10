// corpus.md §5.S.2 R-frozen-state-own-field-written-in-clause ❌ R-Loan: in a clause of an exclusive handler, `p = &self.x`, then `self.x = 5`, then `*p`
// R-Loan clauses 14 and 15 hold in the activation that took the borrow. Unchecked, a shared borrow of an exclusive instance's own state freezes it until a clause of the instance is entered (decision 7842): frozen-referent at `*p`. Before, handler state kept no write stamp and the run ended `value 5`.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect E { tail op go() -> Int; }
handler H(mut x: Int) for E {
    tail go() {
        let p = &self.x;
        self.x = 5;
        *p
    }
}
fn main() -> Int { with h = H(1) { h.go() } }
