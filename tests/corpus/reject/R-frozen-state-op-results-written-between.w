// corpus.md §5.S.2 R-frozen-state-op-results-written-between ❌ R-HandOut, R-Loan: R-frozen-state-reborrow-through-state-borrow with `s = &**p` taken after `*w = 5`: two results of one instance, `w = h.get()` (`&mut *self.m`) and `p = h.peek()` (`&self.m`), meet in the caller as two borrows of its state do (decision 7354)
// Mutant 127681 of R-frozen-state-reborrow-through-state-borrow (stmt-move, `WEIR_MUT_SEED=1`; spikes/r7100-loan/mutate-findings/m127681-min.w), accepted before decision 7354: `p` holds `h`'s state node, below which lies the field loan `&mut x`, so it took no loan of its own, and `*w = 5` went through `&mut x`, ending nothing `p` held. Now `p`'s loan reborrows `x`, where the state's `&mut` points (`state_behind`), and ends `w`'s exclusive loan (R-Loan clause 14), so `*w = 5` is R-Loan, as `&self.m` beside `&mut *self.m` in a clause is (decision 7210). Unchecked, `s` freezes `x` from its making through `p`: frozen-referent at `*s`.
// Decision 7805: `w` borrows `h`'s state, so `h.peek()` while it lives is R-Loan (clause 1), and the write through `w` ends `p`'s loan, which refines the loan the state holds (`result_loan`), at `&**p`; `state_behind` (clause 21) is gone. Unchecked since decision 7840, receiver-loan fires before the frozen-referent read above: a borrow made through the instance's state is used after another of its clauses was entered.
//~ ERROR R-HandOut @14
//~ ERROR R-HandOut @15
//~ ERROR R-Loan @21
//~ ERROR R-Loan @23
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
        let w = h.get();
        let p = h.peek();
        *w = 5;
        let s = &**p;
        *s
    }
}
