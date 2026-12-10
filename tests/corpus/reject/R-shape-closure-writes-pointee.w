// corpus.md §5.T R-shape-closure-writes-pointee ❌ R-Loan Running a closure that writes an `Int` a payload borrows leaves the payload borrow live
// Rejected since decision 644: `bump` writes `x` while the payload borrow `p` reaches the loan `&x` stored in `e` (R-Loan, *Exclusivity*).
//~ ERROR R-Loan @11
enum OptR: forget copy { SomeR(&Int), NoneR }
fn main() -> Int {
    let x = 1;
    let e = SomeR(&x);
    let q = &mut e;
    let bump = || -> Unit { x = x +% 1 };
    match &mut *q {
        SomeR(p) => { bump(); **p },
        NoneR => 0,
    }
}
