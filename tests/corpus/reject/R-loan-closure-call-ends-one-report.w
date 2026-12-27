// corpus.md §5.K.208 R-loan-closure-call-ends-one-report ❌ R-Loan clause 22: `c()` writes through a `&mut a` that `&a` ended, and `*r` reads after it: the write goes through the ended loan, so `r`'s joins the report at the call
// The write stands in the closure's body, not at the call the report names, and `*r` was a second report (decision 16691).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let a = 1;
    let m = &mut a;
    let c = || -> Unit { *m = 4 };
    let r = &a;
    c();
    *r
}
