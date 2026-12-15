// corpus.md §5.S.2 R-frozen-state-op-results-closure ❌ R-HandOut, R-Loan: R-frozen-state-op-results-written-between in a closure capturing the capability `h`: `w = h.get()`, `p = h.peek()`, `*w = 5`, then `**p`
// The closure's body performs on the captured instance as the `with` body does: `p`'s loan reborrows `x`, where `h`'s state's `&mut` points, and ends `w`'s (R-Loan clause 14; decision 7354). Accepted before. Unchecked: frozen-referent at `**p`.
// Decision 7805: `w` borrows `h`'s state, so `h.peek()` while it lives is R-Loan too (clause 1), beside `p`'s ended loan at `**p`. Unchecked since decision 7840, receiver-loan fires before the frozen-referent read above: a borrow made through the instance's state is used after another of its clauses was entered.
//~ ERROR R-HandOut @14
//~ ERROR R-HandOut @15
//~ ERROR R-Loan @22
//~ ERROR R-Loan @24
//~ UNCHECKED violation receiver-loan
effect Rd {
    tail op peek() -> &&mut Int;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let c = || -> Int {
            let w = h.get();
            let p = h.peek();
            *w = 5;
            **p
        };
        c()
    }
}
