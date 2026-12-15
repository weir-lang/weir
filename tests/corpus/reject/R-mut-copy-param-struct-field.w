// corpus.md §5.S.7 R-mut-copy-param-struct-field ❌ R-HandOut, R-Loan: the instance is built on `s.m` of `s: &mut S`, and `*s.m = 5` writes through it (hunt h18) (decision 7940)
// `HS(s.m)` reads the `&mut` out of the place `s.m`: the reborrow `&mut *s.m`, which the write through `s.m` ends.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget { m: &mut Int }
fn g(s: &mut S) -> Int { with a = HS(s.m) { let p = a.peek(); *s.m = 5; *p } }
fn main() -> Int { let n = 1; let s = S { m: &mut n }; g(&mut s) }
