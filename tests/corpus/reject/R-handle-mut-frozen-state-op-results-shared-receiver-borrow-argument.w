// corpus.md §5.S.2 R-handle-mut-frozen-state-op-results-shared-receiver-borrow-argument ❌ R-HandOut, W-Type, R-Loan, R-SharedState: A-frozen-state-op-results-shared-receiver-read with the shared result taken by an op borrowing an argument, `p = h.peeka(&z)`, while `w = h.get()` is live, which nothing observes: rejected all the same
// Formerly A-frozen-state-op-results-shared-receiver-borrow-argument, value 1, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
// Decision 7805: `w`, an `&mut` reborrowed through the state, borrows it exclusively, so `h.peeka(&z)` while it lives is R-Loan too (clause 1). Since decision 7840 that is observed: unchecked, `*w = 5`, a writing borrow made through the `shared` instance's state used after `h.peeka(&z)` entered another of its clauses, is receiver-loan.
//~ ERROR R-HandOut @15
//~ ERROR R-SharedState @15
//~ ERROR R-HandOut @16
//~ ERROR W-Type @16
//~ ERROR R-Loan @23
//~ UNCHECKED violation receiver-loan
effect Rd {
    tail op peeka(a: &Int) -> &&mut Int;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd shared {
    tail peeka(a: &Int) { &self.m }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    let z = 3;
    with h = S(&mut x) {
        let w = h.get();
        let p = h.peeka(&z);
        let v = **p;
        *w = 5;
        v
    }
}
