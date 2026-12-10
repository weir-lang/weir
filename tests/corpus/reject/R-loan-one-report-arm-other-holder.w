// corpus.md §5.S.4 R-loan-one-report-arm-other-holder ❌ R-Loan: an arm writes `n`, ending the shared loans of `p` and `q`, and reads `*p` on the same line; `*q` after the `if` is a mistake of its own: two loans one write ended are two reports (R-Loan clause 22; decisions 7207, 7385)
// `*p` lies outside the write `n = 1`, so `q`'s loan is no other borrow of `p`'s report (`reported_loan` compares spans). `KW.check`'s `loanOnce` compares lines, and took `*p` on the write's line for that report's use until decision 7385 made it ask that the two loans did not end in one run of ends. Unchecked, `*p` reads `n` after the write: frozen-referent.
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let n = 3;
    let p = &n;
    let q = &n;
    if coin() { n = 1; let a = *p; () } else { () };
    *q
}
