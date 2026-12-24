// corpus.md §5.K.34 R-closure-repoint-element ❌ R-Loan: the capture is re-pointed to an array's element by `array_mut`
//~ ERROR R-Loan @9
// `array_mut(&mut v, 0usize)` borrows `v` `&mut`, so the capture may have been given `v`.
//~ UNCHECKED violation frozen-referent
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let v = [2, 3]; let a = 1;
    let r = &mut a;
    let f = || -> Int { let e = array_ref(&v, 0usize); *r = 5; *e };
    r = array_mut(&mut v, 0usize);
    ap(f)
}
