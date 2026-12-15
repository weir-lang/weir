// corpus.md §5.S.7 R-mut-copy-struct-byval-param ❌ R-HandOut, R-Loan: as R-mut-copy-param-struct-field with `s: S` by value (hunt i02) (decision 7940)
// The copy out of the parameter's field is a reborrow of the stand-in it points to.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget { m: &mut Int }
fn g(s: S) -> Int { with a = HS(s.m) { let p = a.peek(); *s.m = 5; *p } }
fn main() -> Int { let n = 1; g(S { m: &mut n }) }
