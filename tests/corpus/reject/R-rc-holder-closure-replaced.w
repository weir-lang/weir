// corpus.md §5.S.6 R-rc-holder-closure-replaced ❌ R-Loan: a closure replacing the captured `c` runs while `s = &*c` lives, which ends the loan of `c` (decision 7820)
// The closure's body assigns its capture `c` through `&mut c`: its call writes `c` (R-Loan clause 15), the place the holder loan lends. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let c = rc[al](1);
    let s = &*c;
    let k = || -> Unit { let o = replace(&mut c, rc[al](7)); destroy[al] o };
    k();
    let v = *s;
    destroy[al] c;
    v
}
