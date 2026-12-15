// corpus.md §5.S.2 R-frozen-state-op-results-shared-receiver ❌ R-HandOut, R-Loan, W-Type, R-SharedState: R-frozen-state-op-results-written-between under a `shared` receiver: `p = h.peek()` ends nothing (R-Loan clause 4), but `**p` is read after `*w = 5`
// A shared result borrowing only a `shared` receiver's state ends no exclusive loan where it is taken, as `unfrozen_state` spares such a borrow in that receiver's clause (A-frozen-state-op-results-shared-receiver-read); its loan still reborrows `x`, so the write through `w` ends it (R-Loan clause 15; decision 7354), and the read of `p` after it is R-Loan. Accepted before. Unchecked: frozen-referent at `**p`.
// Decision 7805: `w`, an `&mut` reborrowed through the state, borrows it exclusively, so even the `shared` use `h.peek()` while it lives is R-Loan (clause 1), beside `p`'s ended loan; clause 21 and `state_behind`, which spared the taking, are gone. Unchecked since decision 7840, receiver-loan fires before the frozen-referent read above: `w`, a writing borrow made through the `shared` instance's state, is used after `h.peek()` entered another of its clauses.
//~ ERROR R-HandOut @16
//~ ERROR R-SharedState @16
//~ ERROR R-HandOut @17
//~ ERROR W-Type @17
//~ ERROR R-Loan @23
//~ ERROR R-Loan @25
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
        *w = 5;
        **p
    }
}
