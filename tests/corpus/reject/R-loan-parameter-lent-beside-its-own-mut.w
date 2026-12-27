// corpus.md §5.D.1 R-loan-parameter-lent-beside-its-own-mut ❌ R-Loan: `s.p` is made a borrow of what `s.w` points to, and the call handed `&mut s` writes through the one and reads the other; what a by-value parameter's `&mut` points to ends as a local's does
//~ ERROR R-Loan @8
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, w: &mut Int }
fn both(s: &mut S) -> Int { *s.w = 5; *s.p }
fn next(s: &mut S) -> Unit { *s.w = 5 }
fn a(s: S) -> Int { s.p = &*s.w; both(&mut s) }
fn b(s: S) -> Int { let z = &*s.w; s.p = z; next(&mut s); *s.p }
fn main() -> Int { let p = 1; let w = 2; a(S { p: &p, w: &mut w }) }
