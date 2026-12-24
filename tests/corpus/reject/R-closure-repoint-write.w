// corpus.md §5.K.34 R-closure-repoint-write ❌ R-Loan: a handed-on closure reads a shared borrow of `b` after writing through a capture re-pointed to `b`
//~ ERROR R-Loan @9
// The literal is judged before `r = &mut b`, and in its body `r` holds an exclusive loan of `b` all the same (W-ClosureBorrow clause 7).
//~ UNCHECKED violation frozen-referent
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = 1; let b = 2;
    let r = &mut a;
    let f = || -> Int { let s = &b; *r = 5; *s };
    r = &mut b;
    ap(f)
}
