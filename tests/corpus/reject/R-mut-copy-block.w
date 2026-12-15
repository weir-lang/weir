// corpus.md §5.S.7 R-mut-copy-block ❌ R-HandOut, R-Loan: the instance is built on a block `{ r }` (hunt h07) (decision 7940)
// The block's tail reads `r` by value: a copy, so the reborrow `&mut *r`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { with a = HS({ r }) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
