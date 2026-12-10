// corpus.md §5.S.4 R-loan-one-report-guard-two-loans ❌ R-Loan: after an earlier report, an `on_abort` guard no abort point runs reads two ended shared borrows, `p` and `q`, and each is read again after it: the guard's two reports are the only ones for those loans (R-Loan clause 22; decision 7385)
// `restore_diags` puts each of the guard's diagnostics back with the loan reports made for it, matched by the diagnostic's place past the mark the guard's check started at: the mark is 1 here (`s`'s report) and `q`'s report is the guard's second, so a report matched to the wrong diagnostic, or to none, leaves `*p` or `*q` after the guard a report of its own at line 18 or 19 (mutation survivors `loans.rs` `restore_diags` `mark + j` `+ → *`, `+ → -`, decision 7387). Unchecked, `*s` reads `k` after the write: frozen-referent.
//~ ERROR R-Loan @10
//~ ERROR R-Loan @17
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let k = 0;
    let s = &k;
    k = 1;
    let e = *s;
    let n = 1;
    let m = 2;
    let p = &n;
    let q = &m;
    n = 3;
    m = 4;
    let x = 5 on_abort { let a = *p; let b = *q; () };
    let c = *p;
    let d = *q;
    e +% c +% d +% x
}
