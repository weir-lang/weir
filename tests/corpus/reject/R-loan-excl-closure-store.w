// corpus.md §5.S.2 R-loan-excl-closure-store ❌ R-Loan a closure stores `&x` through a captured `&mut r`; the code then writes `x` and reads `*r`
// The loan the body takes of the capture `x` is taken again at each call, and the stored borrow holds it, so `x = 5` ends it (decision 644). Static only: the run reads 5.
//~ ERROR R-Loan @12
fn main() -> Int {
    let x = 1;
    let y = 2;
    let r = &y;
    let rr = &mut r;
    let c = || -> Unit { *rr = &x; };
    c();
    x = 5;
    *r
}
