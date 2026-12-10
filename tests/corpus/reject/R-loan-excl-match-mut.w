// corpus.md §5.S.2 R-loan-excl-match-mut ❌ R-Loan `let r = &e; match &mut e { V(q) => *q = 2, … }; *r`
// `match &mut e` is an `&mut` of `e`: it ends the loan `r` holds (decision 644). Static only.
//~ ERROR R-Loan @9
enum E: forget copy { V(Int), N }
fn main() -> Int {
    let e = V(1);
    let r = &e;
    match &mut e { V(q) => { *q = 2; }, N => () };
    match *r { V(n) => n, N => 0 }
}
