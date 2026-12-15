// corpus.md §5.S.7 R-mut-copy-if ❌ R-HandOut, R-Loan: the instance is built on `if c { r } else { r }` (hunt h08) (decision 7940)
// Each branch's copy is a reborrow of `*r`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int, c: Bool) -> Int { with a = HS(if c { r } else { r }) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n, true) }
