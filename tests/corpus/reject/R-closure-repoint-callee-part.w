// corpus.md §5.K.34 R-closure-repoint-callee-part ❌ R-Loan: as R-closure-repoint, the capture given what a callee lends of `&mut b`, a part of it no field here names
//~ ERROR R-Loan @13
// The place lent is `b` whole, and the pointee's type says the borrow lies below it. Accepted at 17c1399a7.
//~ UNCHECKED violation frozen-referent
struct T: forget { x: Int }
struct S: forget { f: T }
fn get(w: &mut S) -> &mut T { &mut (*w).f }
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let b = S { f: T { x: 2 } }; let a = T { x: 1 }; let r = &mut a;
    let f = || -> Int { let s = &b.f.x;
        (*r).x = 5;
        *s };
    r = get(&mut b);
    ap(f)
}
