// corpus.md §5.K.34 R-closure-repoint-box ❌ R-Loan: the capture is a `Box` of an `&mut`, which a call handed `&mut *c` re-points without naming the capture
//~ ERROR R-Loan @10
// Past a `Box` a borrow changes by a name other than the capture's (W-ClosureBorrow clause 6).
//~ UNCHECKED violation frozen-referent
fn ap(f: fn() -> Int) -> Int { f() }
fn put(p: &mut &mut Int, m: &mut Int) -> Unit { *p = m }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = 1; let b = 2;
    let c = new[al] (&mut a);
    let f = || -> Int { let s = &b; **c = 5; *s };
    put(&mut *c, &mut b);
    let r = ap(f);
    destroy[fr] c;
    r
}
