// corpus.md §5.S.7 R-mut-copy-holder-two-instances ❌ R-HandOut, R-Loan: one `copy` holder parameter handed whole to two instances, the outer one's clause writing through its copy (hunt k07) (decision 7940)
// Each construction copies the holder: two reborrows of what `s.m` points to, the second ending the first.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @12
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect Y { linear op wait() -> Unit; }
handler HY(mut q: &mut Int) for Y { linear wait() cont k { *self.q = 5; resume k(()) } }
struct S: forget copy { m: &mut Int }
handler HSS(mut s: S) for Pk2 shared { tail peek() { &*self.s.m } }
handler HYS(mut s: S) for Y { linear wait() cont k { *self.s.m = 5; resume k(()) } }
fn g(s: S) -> Int { with y = HYS(s) { with a = HSS(s) { let p = a.peek(); y.wait(); *p } } }
fn main() -> Int { let n = 1; g(S { m: &mut n }) }
