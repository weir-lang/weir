// corpus.md §5.S.7 R-mut-copy-struct-into-handler ❌ R-HandOut, R-Loan: the instance's state is the literal `S { m: r }` (hunt h02) (decision 7940)
// As R-mut-copy-struct-literal-field with the literal handed whole to the constructor.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget { m: &mut Int }
handler HSS(mut s: S) for Pk2 shared { tail peek() { &*self.s.m } }
fn g(r: &mut Int) -> Int { with a = HSS(S { m: r }) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
