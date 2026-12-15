// corpus.md §5.S.2 R-state-lend-field-mut-write-under-result ❌ R-HandOut, R-Loan: the instance is built from a struct field `HI(s.m)`, then `*s.m = 5` writes under the result
// Found by the StateKernel hunt (c50): R-state-lend-outside-mut-write-under-result through a field.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
struct S: forget { m: &mut Int }
handler HI(mut h: &mut Int) for Pk2 { tail peek() { &*self.h } }
fn main() -> Int { let n = 1; let s = S { m: &mut n }; with a = HI(s.m) { let p = a.peek(); *s.m = 5; *p } }
