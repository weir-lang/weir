// corpus.md §5.S.7 R-mut-copy-mono-id ❌ R-HandOut, R-Loan: the instance is built on `id(r)` with `fn id(x: &mut Int) -> &mut Int` (hunt h06) (decision 7940)
// As R-mut-copy-generic-id at a monomorphic identity.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn id(x: &mut Int) -> &mut Int { x }
fn g(r: &mut Int) -> Int { with a = HS(id(r)) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
