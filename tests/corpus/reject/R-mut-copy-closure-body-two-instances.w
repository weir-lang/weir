// corpus.md §5.S.7 R-mut-copy-closure-body-two-instances ❌ R-HandOut, R-Loan: R-mut-copy-two-instances-outer-write inside a closure capturing `r` (hunt k02) (decision 7940)
// Each constructor argument is a reborrow of the captured `r`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect Y { linear op wait() -> Unit; }
handler HY(mut q: &mut Int) for Y { linear wait() cont k { *self.q = 5; resume k(()) } }
fn main() -> Int { let n = 1; let r = &mut n; let c = || -> Int { with y = HY(r) { with a = HS(r) { let p = a.peek(); y.wait(); *p } } }; c() }
