// corpus.md §5.S.7 R-mut-copy-clause-param ❌ R-HandOut, R-Loan: a clause's `&mut` parameter `x` is copied into an instance and written while `p` lives (hunt h26) (decision 7940)
// A clause parameter is received storage (R-Loan clause 18): its copy is a reborrow as a function parameter's is.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect C { tail op c(x: &mut Int) -> Int; }
handler HC() for C { tail c(x: &mut Int) { with a = HS(x) { let p = a.peek(); *x = 5; *p } } }
fn main() -> Int { let n = 1; with c = HC() { c.c(&mut n) } }
