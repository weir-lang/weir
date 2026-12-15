// corpus.md §5.S.2 R-frozen-state-op-results-three-fields ❌ R-HandOut, R-Loan: R-frozen-state-op-results-two-fields with a third `&mut` field, `P3 { a: &mut x, b: &mut y, c: &mut z }`; `*p` is read after `*w = 5`
// Every op result of this instance holds the three field loans as top own loans, and refines each exclusive one (`result_sources`, decision 7354): the write through `w`'s exclusive loan ends `p`'s shared one, and `*p` is R-Loan. With the bound on the count of top loans inverted (more than two refine none), no result took a loan and the program was accepted (mutation survivor `loans.rs:851:22`, decision 7383; op-result matrix state `three`). Unchecked: frozen-referent at `*p`.
// Decision 7805: `w` borrows `h`'s state, so `h.peekd()` while it lives is R-Loan too (clause 1), beside `p`'s ended loan at `*p`. Unchecked since decision 7840, receiver-loan fires before the frozen-referent read above: a borrow made through the instance's state is used after another of its clauses was entered.
//~ ERROR R-HandOut @15
//~ ERROR R-HandOut @16
//~ ERROR R-Loan @24
//~ ERROR R-Loan @26
//~ UNCHECKED violation receiver-loan
struct P3: forget { a: &mut Int, b: &mut Int, c: &mut Int }
effect Rd {
    tail op peekd() -> &Int;
    tail op get() -> &mut Int;
}
handler S(mut m: P3) for Rd {
    tail peekd() { &*self.m.a }
    tail get() { &mut *self.m.a }
}
fn main() -> Int {
    let x = 1;
    let y = 2;
    let z = 3;
    with h = S(P3 { a: &mut x, b: &mut y, c: &mut z }) {
        let w = h.get();
        let p = h.peekd();
        *w = 5;
        *p
    }
}
