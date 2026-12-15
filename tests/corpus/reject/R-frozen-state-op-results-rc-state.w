// corpus.md §5.S.2 R-frozen-state-op-results-rc-state ❌ R-HandOut, R-Loan, W-Type: R-frozen-state-op-results-written-between with the `&mut x` held in an `Rc` in the state: `peek() { &self.m }` (`-> &Rc[heap] &mut Int`), `get() { &mut **self.m }`, `***p` read after `*w = 5`
// `p`'s loan reborrows where the `&mut` the state's `Rc` holds points, `x` (`held_reach`), and ends `w`'s (R-Loan clause 14; decision 7354). Accepted before. Unchecked: frozen-referent at `***p`.
// Decision 7805: `w` borrows `h`'s state, so `h.peek()` while it lives is R-Loan too (clause 1), beside `p`'s ended loan at `***p`. Unchecked since decision 7840, receiver-loan fires before the frozen-referent read above: a borrow made through the instance's state is used after another of its clauses was entered.
//~ ERROR R-HandOut @14
//~ ERROR W-Type @15
//~ ERROR R-Loan @22
//~ ERROR R-Loan @24
//~ UNCHECKED violation receiver-loan
effect Rd {
    tail op peek() -> &Rc[heap] &mut Int;
    tail op get() -> &mut Int;
}
handler S[fr: Free[heap]](mut m: Rc[heap] &mut Int) for Rd {
    tail peek() { &self.m }
    tail get() { &mut **self.m }
    finally { let b = self.m; destroy[fr] b }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let x = 1;
    with h = S[fr](rc[al](&mut x)) {
        let w = h.get();
        let p = h.peek();
        *w = 5;
        ***p
    }
}
