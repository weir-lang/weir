// corpus.md §5.S.7 R-mut-copy-generic-id-let ❌ R-HandOut, R-Loan: `let q = id<&mut Int>(r)` then the instance on `q` (hunt i19) (decision 7940)
// As R-mut-copy-generic-id through a `let`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn id<T>(x: T) -> T { x }
fn g(r: &mut Int) -> Int { let q = id<&mut Int>(r); with a = HS(q) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
