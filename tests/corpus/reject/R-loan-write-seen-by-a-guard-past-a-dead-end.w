// corpus.md §5.K.207 R-loan-write-seen-by-a-guard-past-a-dead-end ❌ R-Loan: past a call that never returns, `a` is written while `b` borrows it, and an `on_abort` block there reads through `b`: a guard in dead code is judged too
// As R-loan-write-after-a-call-that-never-returns, the use in a guard.
//~ ERROR R-Loan @5
//~ UNCHECKED outcome
fn main[p: Panic]() -> Int { let a = 8; let b = &a; let n: Int = p.panic("m"); a = 1; let c = 1 on_abort { let d = *b; }; 0 }
