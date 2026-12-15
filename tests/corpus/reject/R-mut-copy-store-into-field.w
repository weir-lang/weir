// corpus.md §5.S.7 R-mut-copy-store-into-field ❌ R-HandOut, R-Loan: `s.m = r` stores a copy of the parameter into a field the instance is built on (hunt h28) (decision 7940)
// The stored value is the reborrow `&mut *r`; the write through `r` ends it.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget { m: &mut Int }
fn g(r: &mut Int, s: &mut S) -> Int { s.m = r; with a = HS(s.m) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; let k = 0; let s = S { m: &mut k }; g(&mut n, &mut s) }
