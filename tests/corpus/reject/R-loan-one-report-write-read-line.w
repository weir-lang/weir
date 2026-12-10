// corpus.md §5.S.4 R-loan-one-report-write-read-line ❌ R-Loan: R-loan-one-report-arm-other-holder in a straight line: the write `n = 1` and the read `*p` share a line, `*q` follows on the next: two loans one write ended are two reports (R-Loan clause 22; decision 7385)
// The neighbour without the `if`: the line of `p`'s report is the line `q`'s loan ended on, which is no use of `p`'s. Unchecked, `*p` reads `n` after the write: frozen-referent.
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let n = 3;
    let p = &n;
    let q = &n;
    n = 1; let a = *p;
    *q
}
