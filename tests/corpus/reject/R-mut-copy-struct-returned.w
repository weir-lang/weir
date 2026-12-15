// corpus.md §5.S.7 R-mut-copy-struct-returned ❌ R-HandOut, R-Loan: a callee returns `S { m: r }` built from its parameter; the instance is built on its field (hunt i06) (decision 7940)
// The call operand `r` is a reborrow carried into the returned struct's field.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget { m: &mut Int }
fn mk(r: &mut Int) -> S { S { m: r } }
fn g(r: &mut Int) -> Int { let s = mk(r); with a = HS(s.m) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
