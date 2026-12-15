// corpus.md §5.S.7 R-mut-copy-struct-literal-field ❌ R-HandOut, R-Loan: `let s = S { m: r }` copies the parameter into a struct literal and the instance is built on `s.m` (hunt h01) (decision 7940)
// A struct literal's field operand is a copy: `s.m` holds the reborrow `&mut *r`, and so does the instance built on `s.m`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget { m: &mut Int }
fn g(r: &mut Int) -> Int { let s = S { m: r }; with a = HS(s.m) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
