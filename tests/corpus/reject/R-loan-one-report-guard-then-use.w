// corpus.md §5.S.4 R-loan-one-report-guard-then-use ❌ R-Loan: a shared borrow `w` a write ended is read in an `on_abort` guard no abort point runs, then after it: one mistake is one report, the guard's, which counts after its guarded expression's uses and before the code after it (R-Loan clause 22; decisions 7207, 7385)
// `check_on_abort` puts the guard's report back with its loan report (`restore_diags`), so the read `*w` after the guard adds its blame there; before decision 7385 it was a report of its own at line 10, which `KW.check` never made. Unchecked, `*w` reads `n` after the write: frozen-referent.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let n = 6;
    let w = &n;
    n = 1;
    let z = 4 on_abort { let q = *w; () };
    *w +% z
}
