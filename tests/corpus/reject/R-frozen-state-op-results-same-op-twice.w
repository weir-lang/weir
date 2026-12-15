// corpus.md §5.S.2 R-frozen-state-op-results-same-op-twice ❌ R-HandOut, R-Loan: one op performed twice: `w = h.get()`, then `w1 = h.get()` and `p = &*w1`, then `*w = 5` and `*p`
// Two exclusive results of one instance reach `x`: the shared reborrow `&*w1` through the second ends the first's loan (R-Loan clause 14), so the write through `w` is R-Loan. Refused before the fix too; the row of hole 7354's matrix where one op stands for both results. Unchecked: frozen-referent at `*p`.
// Decision 7805: `w` borrows `h`'s state, so the second `h.get()` while it lives is R-Loan too (clause 1). Unchecked since decision 7840, receiver-loan fires before the frozen-referent read above: a borrow made through the instance's state is used after another of its clauses was entered.
//~ ERROR R-HandOut @12
//~ ERROR R-Loan @18
//~ ERROR R-Loan @20
//~ UNCHECKED violation receiver-loan
effect Rd {
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let w = h.get();
        let w1 = h.get();
        let p = &*w1;
        *w = 5;
        *p
    }
}
