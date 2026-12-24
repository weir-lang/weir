// corpus.md §5.K.34 R-closure-repoint-boxed-param ❌ R-Loan: as R-closure-repoint-param-borrow, the `&mut` in a box received by value and the capture given a field of what it points to
//~ ERROR R-Loan @11
// The referent is typed by the box, so its place is not known to be exactly what the pointer names.
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int }
struct S: forget { f: Tok }
fn ap(f: fn() -> Int) -> Int { f() }
fn go[fr: Free](b: Box[_] &mut S) -> Int {
    let a = Tok { x: 1 }; let r = &mut a;
    let f = || -> Int { let s = &(**b).f.x; (*r).x = 5;
        *s };
    r = &mut (**b).f;
    let z = ap(f); destroy[fr] b; z
}
fn main[al: Alloc, fr: Free]() -> Int {
    let i = S { f: Tok { x: 2 } };
    let b: Box[_] &mut S = new[al] (&mut i);
    go[fr](b)
}
