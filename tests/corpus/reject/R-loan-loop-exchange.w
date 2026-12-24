// corpus.md §5.L.4 R-loan-loop-exchange ❌ R-Loan: cursors re-pointed at each other in a loop: an iteration takes its loans anew, through those the ones before took, so a use of one cursor ends what was borrowed through the other as with the body written out (ledger row 62; decision 16263)
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let a = 1;
    let c = 3;
    let r = &mut a;
    let k = &mut c;
    for i in 0..2 { k = &mut *r; r = &mut *k; };
    let e = &*k;
    *r = 7;
    *e
}
