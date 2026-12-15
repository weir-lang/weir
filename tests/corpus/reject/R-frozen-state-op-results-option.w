// corpus.md §5.S.2 R-frozen-state-op-results-option ❌ R-HandOut, R-Loan: R-frozen-state-op-results-written-between with the shared result in an `Option`: `p = h.peeko()` (`Some(&self.m)`, `-> Option<&&mut Int>`), read by a `match` after `*w = 5`
// A value whose every borrow position is shared lends shared as a shared borrow does (`lends_shared`), so `p`'s loan reborrows `x`, where `h`'s state's `&mut` points, and ends `w`'s (R-Loan clause 14; decision 7354). Accepted before. Unchecked: frozen-referent at `**q`.
// Decision 7805: `w` borrows `h`'s state, so `h.peeko()` while it lives is R-Loan too (clause 1), beside `p`'s ended loan at the `match`. Unchecked since decision 7840, receiver-loan fires before the frozen-referent read above: a borrow made through the instance's state is used after another of its clauses was entered.
//~ ERROR R-HandOut @14
//~ ERROR R-HandOut @15
//~ ERROR R-Loan @21
//~ ERROR R-Loan @23
//~ UNCHECKED violation receiver-loan
effect Rd {
    tail op peeko() -> Option<&&mut Int>;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peeko() { Some<&&mut Int>(&self.m) }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let w = h.get();
        let p = h.peeko();
        *w = 5;
        match p {
            Some(q) => **q,
            None => 0,
        }
    }
}
