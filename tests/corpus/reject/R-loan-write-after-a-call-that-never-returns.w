// corpus.md §5.K.207 R-loan-write-after-a-call-that-never-returns ❌ R-Loan: `a` is written while `b` borrows it, after a `let` whose value is `p.panic(…)`: code past a call that never returns is judged as if it ran
// Unchecked the run ends at the panic.
//~ ERROR R-Loan @5
//~ UNCHECKED outcome
fn main[p: Panic]() -> Int { let a = 8; let b = &a; let n: Int = p.panic("m"); a = 1; *b }
