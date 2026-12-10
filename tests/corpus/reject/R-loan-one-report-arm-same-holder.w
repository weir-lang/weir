// corpus.md §5.S.4 R-loan-one-report-arm-same-holder ❌ R-Loan: R-loan-one-report-arm-other-holder with one holder: `*p` after the `if` is the arm's mistake again, one report at the arm (R-Loan clause 22; decision 7207)
// The arm's report is the loan's, whatever path a later use joins from: the read after the `if` adds its blame there. Unchecked, `*p` reads `n` after the write: frozen-referent.
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let n = 3;
    let p = &n;
    if coin() { n = 1; let a = *p; () } else { () };
    *p
}
