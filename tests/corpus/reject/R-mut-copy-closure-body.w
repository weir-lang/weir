// corpus.md §5.S.7 R-mut-copy-closure-body ❌ R-HandOut, R-Loan: the instance is built on a captured `r` inside a closure body that writes `*r` while `p` lives (hunt k01) (decision 7940)
// As R-mut-copy-param-instance-write inside a closure.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { let c = || -> Int { with a = HS(r) { let p = a.peek(); *r = 5; *p } }; c() }
fn main() -> Int { let n = 1; g(&mut n) }
