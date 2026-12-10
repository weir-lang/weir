// corpus.md §5.S.2 R-frozen-state-shared-clause-callee ❌ R-Loan, R-SharedState: R-frozen-state-own-field-shared-receiver with the borrow lent back by a function
// A clause of a `shared` handler borrows its `mut` field (R-SharedState clause 8), hands the borrow to `id`, writes the field and reads what `id` lent back. The borrow is a clause's, not a `finally`'s (`Access::fin` unset), so it is fresh `Fresh::Own` and freezes the state's own storage: the unchecked run reports frozen-referent at the read, where before it read the 5 written (backlog L23 item 18).
//~ ERROR R-Loan @12
//~ ERROR R-SharedState @10
//~ UNCHECKED violation frozen-referent
effect E { tail op go() -> Int; }
fn id(p: &Int) -> &Int { p }
handler H(mut x: Int) for E shared {
    tail go() {
        let p = id(&self.x);
        self.x = 5;
        *p
    }
}
fn main() -> Int { with h = H(1) { h.go() } }
