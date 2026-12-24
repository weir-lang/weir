// corpus.md §5.K.34 R-closure-repoint-reborrow ❌ R-Loan: as R-closure-repoint-write, the write through a reborrow taken before the shared borrow
//~ ERROR R-Loan @9
// `&mut *r` lends what `r` may have been given too, so `&b` ends it.
//~ UNCHECKED violation frozen-referent
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = 1; let b = 2;
    let r = &mut a;
    let f = || -> Int { let t = &mut *r; let s = &b; *t = 5; *s };
    r = &mut b;
    ap(f)
}
