// corpus.md §5.K.40 R-par-slots-only-body-write ❌ R-Loan R-Spawn: a `par` whose branches touch only the `Slots` table, no field that carries a borrow, lets the resumed `with` body write what `self.r` borrows
// Rejected since decision 644: The body writes `n` while `e`'s field `r` borrows it: the instance holds the loan `&n` until the `with` ends, whatever the `par` does (R-Loan, *Exclusivity*). Before: Branch 0 resumes the body, which writes `n`; no branch reads `*self.r`, and `self.s` is a synchronised cell, so nothing reads `n` beside the body (decision 553). Value 5. (kills `src/check/builtins.rs:1073:24: replace == with != in Checker<'p>::check_par`, `src/check/builtins.rs:1074:21: replace && with || in Checker<'p>::check_par`, `src/check/builtins.rs:1074:24: delete ! in Checker<'p>::check_par`, `src/check/builtins.rs:1075:21: replace && with || in Checker<'p>::check_par`, `src/check/builtins.rs:1079:38: replace && with || in Checker<'p>::check_par`, `src/check/builtins.rs:1135:29: replace && with || in Checker<'p>::check_par`: each counts `self.s`, or a `par` that reads no borrowing field, as reading `*self.r`)
//~ ERROR R-Loan @22
effect E { once op wait() -> Unit; }
handler H[th: Threads](s: Slots[Unit, once], r: &Int) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else { () }
            } else { () }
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
