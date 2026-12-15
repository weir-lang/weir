// corpus.md §5.S.7 R-mut-copy-deref-mutmut ❌ R-HandOut, R-Loan: the instance is built on `*rr` of `rr: &mut &mut Int`, written through `**rr` (hunt i13) (decision 7940)
// Reading `*rr` by value copies the inner `&mut`: the reborrow `&mut **rr`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(rr: &mut &mut Int) -> Int { with a = HS(*rr) { let p = a.peek(); **rr = 5; *p } }
fn main() -> Int { let n = 1; let r = &mut n; g(&mut r) }
