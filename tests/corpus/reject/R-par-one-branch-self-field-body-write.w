// corpus.md §5.K.40 R-par-one-branch-self-field-body-write ❌ R-Loan R-Spawn: a one-branch `par` that resumes the body and then reads `*self.r` runs them one after the other, so the body may write what `self.r` borrows
// Rejected since decision 644: The body writes `n` while `e`'s field `r` borrows it: the instance holds the loan `&n` until the `with` ends, whatever the `par` does (R-Loan, *Exclusivity*). Before: With two branches or more a resuming branch runs the body beside one reading `*self.r`; with one, the read follows the resume on the same thread (decision 553). Value 5. (kills `src/check/builtins.rs:1135:14: replace > with >= in Checker<'p>::check_par`, `src/check/builtins.rs:1135:18: replace && with || in Checker<'p>::check_par`)
//~ ERROR R-Loan @22
effect E { once op wait() -> Unit; }
handler H[th: Threads](s: Slots[Unit, once], r: &Int) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..1 {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else { () };
            let x = *self.r;
            ()
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = 0;
    with e = H[th](slots[al](), &n) {
        e.wait();
        n = 5
    };
    n
}
