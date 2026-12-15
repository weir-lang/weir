// corpus.md §5.S.2 R-frozen-state-op-results-two-fields ❌ R-HandOut, R-Loan: an instance whose state holds two `&mut`s, `P2 { a: &mut x, b: &mut y }`; `w = h.get()` (`&mut *self.m.a`) and `p = h.peekd()` (`&*self.m.a`) both reach `x`, and `*p` is read after `*w = 5`
// Every op result of this instance holds both field loans, `&mut x` and `&mut y`, so no one of them is its direct loan and, before decision 7354, no result took a loan at all: the write met nothing `p` held. A result now refines each of its top own loans where several are and one is exclusive (`result_sources`), shared where its type lends shared (`lends_shared`): the write through `w`'s exclusive loan ends `p`'s shared one (R-Loan clause 15), and `*p` is R-Loan. `p` (`&Int`) reaches no `&mut`, so its taking ends nothing (`state_behind`). The checker cannot tell `&*self.m.a` from `&*self.m.b` behind the declarations alone (invariant 6), so the disjoint form meets too. Unchecked: frozen-referent at `*p`.
// Decision 7805: `w` borrows `h`'s state, so `h.peekd()` while it lives is R-Loan too (clause 1), beside `p`'s ended loan at `*p`; `state_behind` is deleted (R-Loan clause 21). Unchecked since decision 7840, receiver-loan fires before the frozen-referent read above: a borrow made through the instance's state is used after another of its clauses was entered.
//~ ERROR R-HandOut @15
//~ ERROR R-HandOut @16
//~ ERROR R-Loan @23
//~ ERROR R-Loan @25
//~ UNCHECKED violation receiver-loan
struct P2: forget { a: &mut Int, b: &mut Int }
effect Rd {
    tail op peekd() -> &Int;
    tail op get() -> &mut Int;
}
handler S(mut m: P2) for Rd {
    tail peekd() { &*self.m.a }
    tail get() { &mut *self.m.a }
}
fn main() -> Int {
    let x = 1;
    let y = 2;
    with h = S(P2 { a: &mut x, b: &mut y }) {
        let w = h.get();
        let p = h.peekd();
        *w = 5;
        *p
    }
}
