// corpus.md §5.S.7 R-mut-copy-two-fields-callee ❌ R-HandOut, R-Loan: R-mut-copy-two-fields with the literal handed to a callee that builds the instance (hunt k10) (decision 7940)
// Inside `h`, `t.a` and `t.b` are copies of one received field type; the instance's reborrow of `*t.a` is ended by the write through `t.b`, a stand-in each points to [INFERENCE: the report names the call site's literal].
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct P2: forget { a: &mut Int, b: &mut Int }
fn h(t: P2) -> Int { with x = HS(t.a) { let p = x.peek(); *t.b = 5; *p } }
fn g(r: &mut Int) -> Int { h(P2 { a: r, b: r }) }
fn main() -> Int { let n = 1; g(&mut n) }
