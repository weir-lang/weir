// corpus.md §5.S.2 R-handle-mut-frozen-state-op-results-shared-receiver-read ❌ R-HandOut, W-Type, R-Loan, R-SharedState: R-frozen-state-op-results-shared-receiver's former neighbour, `**p` read before `*w = 5`, with `w = h.get()` taken first, which nothing observes: rejected all the same
// Formerly A-frozen-state-op-results-shared-receiver-read, value 1, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
// Decision 7805: `w`, an `&mut` reborrowed through the state, borrows it exclusively, so `h.peek()` while it lives is R-Loan too (clause 1). Since decision 7840 that is observed: unchecked, `*w = 5`, a writing borrow made through the `shared` instance's state used after `h.peek()` entered another of its clauses, is receiver-loan.
//~ ERROR R-HandOut @15
//~ ERROR R-SharedState @15
//~ ERROR R-HandOut @16
//~ ERROR W-Type @16
//~ ERROR R-Loan @22
//~ UNCHECKED violation receiver-loan
effect Rd {
    tail op peek() -> &&mut Int;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd shared {
    tail peek() { &self.m }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let w = h.get();
        let p = h.peek();
        let v = **p;
        *w = 5;
        v
    }
}
