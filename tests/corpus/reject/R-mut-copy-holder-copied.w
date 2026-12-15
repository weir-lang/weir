// corpus.md §5.S.7 R-mut-copy-holder-copied ❌ R-HandOut, R-Loan: a `copy` struct `S { m: r }` is copied `s2 = s`, the instance built on `s2`, and `*s.m = 5` writes through the original (hunt k05) (decision 7940)
// A `copy` value holding an `&mut` reborrows through it when copied (clause 14): `s2` holds an exclusive loan of what `s.m` points to, which the write through `s.m` ends.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget copy { m: &mut Int }
handler HSS(mut s: S) for Pk2 shared { tail peek() { &*self.s.m } }
fn g(r: &mut Int) -> Int { let s = S { m: r }; let s2 = s; with a = HSS(s2) { let p = a.peek(); *s.m = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
