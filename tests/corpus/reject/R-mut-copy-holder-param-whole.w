// corpus.md §5.S.7 R-mut-copy-holder-param-whole ❌ R-HandOut, R-Loan: a by-value `copy` struct parameter `s` is handed whole to an instance and written through `s.m` (hunt k06) (decision 7940)
// The holder's copy reborrows what `s.m` points to; the write through `s.m` ends it.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget copy { m: &mut Int }
handler HSS(mut s: S) for Pk2 shared { tail peek() { &*self.s.m } }
fn g(s: S) -> Int { with a = HSS(s) { let p = a.peek(); *s.m = 5; *p } }
fn main() -> Int { let n = 1; g(S { m: &mut n }) }
