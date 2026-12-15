// corpus.md §5.S.7 R-mut-copy-two-fields ❌ R-HandOut, R-Loan: `P2 { a: r, b: r }`: the instance is built on `t.a` and `*t.b = 5` writes through the other copy (hunt k09) (decision 7940)
// The second field's copy ends the first field's reborrow at the literal; `t.a` handed on uses it ended.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct P2: forget { a: &mut Int, b: &mut Int }
fn g(r: &mut Int) -> Int { let t = P2 { a: r, b: r }; with x = HS(t.a) { let p = x.peek(); *t.b = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
