// corpus.md §5.S.4 R-loan-one-report-across-on-abort ❌ R-Loan: an `&mut n` the shared borrow `&n` ended is used, an `on_abort` follows, and the `&mut` is used again: one mistake is one report across the guard's check too (R-Loan clause 14; decisions 7207, 7348)
// `check_on_abort` drops what its trial check of the guard reported, and with it only the loan reports made there (`loan_reports` below its mark stay): the later write `*m = 2` and the read `*w` belong to line 9's report, as they would with no `on_abort` between. Unchecked, `*w` reads `n` after the writes through `m`: frozen-referent.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    *m = 1;
    let z = 3 on_abort { () };
    *m = 2;
    *w +% z
}
