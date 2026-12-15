// corpus.md §5.S.7 R-mut-copy-two-instances-struct ❌ R-HandOut, R-Loan: R-mut-copy-two-instances-outer-write on copies out of one struct field `s.m` (hunt h12) (decision 7940)
// Each `s.m` read is the reborrow `&mut *s.m`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect Y { linear op wait() -> Unit; }
handler HY(mut q: &mut Int) for Y { linear wait() cont k { *self.q = 5; resume k(()) } }
struct S: forget { m: &mut Int }
fn main() -> Int { let n = 1; let r = &mut n; let s = S { m: r }; with y = HY(s.m) { with a = HS(s.m) { let p = a.peek(); y.wait(); *p } } }
