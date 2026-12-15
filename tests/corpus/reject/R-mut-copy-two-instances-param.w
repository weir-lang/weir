// corpus.md §5.S.7 R-mut-copy-two-instances-param ❌ R-HandOut, R-Loan: R-mut-copy-two-instances-outer-write on a function's `&mut` parameter (hunt h11) (decision 7940)
// Both constructor arguments are reborrows of the parameter's referent.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect Y { linear op wait() -> Unit; }
handler HY(mut q: &mut Int) for Y { linear wait() cont k { *self.q = 5; resume k(()) } }
fn g(r: &mut Int) -> Int { with y = HY(r) { with a = HS(r) { let p = a.peek(); y.wait(); *p } } }
fn main() -> Int { let n = 1; g(&mut n) }
