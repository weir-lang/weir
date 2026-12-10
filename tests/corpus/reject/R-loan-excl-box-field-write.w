// corpus.md §5.K.54 R-loan-excl-box-field-write ❌ R-Loan: `r.x = 5` through `r: &mut Box P` writes the box's contents, ending the loan `&mut **r` took of them
// (kills `src/check/loans.rs:457:13: delete match arm Ty::Boxed(..) in Checker<'_>::deref_unknown` and `src/check/loans.rs:458:17: delete field path from struct LoanPlace expression in Checker<'_>::deref_unknown`) past the borrow, the field step goes through the box: its path is `*.x`, which `**r`'s `*` covers.
//~ ERROR R-Loan @10
struct P: forget { x: Int, y: Int }
fn main[al: Alloc]() -> Int {
    let b = new[al] P { x: 1, y: 2 };
    let r = &mut b;
    let q = &mut **r;
    r.x = 5;
    let v = (*q).y;
    destroy b;
    v
}
