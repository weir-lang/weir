// corpus.md §5.S.7 R-mut-copy-generic-id ❌ R-HandOut, R-Loan: the instance is built on `id<&mut Int>(r)`, a copy returned through a generic identity (hunt h05) (decision 7940)
// The operand of `id` is the reborrow `&mut *r`, and the result carries it, so the write through `r` ends the instance's loan.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn id<T>(x: T) -> T { x }
fn g(r: &mut Int) -> Int { with a = HS(id<&mut Int>(r)) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
