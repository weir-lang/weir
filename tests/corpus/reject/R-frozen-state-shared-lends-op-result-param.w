// corpus.md §5.S.2 R-frozen-state-shared-lends-op-result-param ❌ R-HandOut, R-Loan: R-frozen-state-shared-lends-op-result with the `&mut` a parameter, written through the parameter
// Decision 7968's parameter form: `f`'s `r` is the root of `gi`'s `&mut`, and the write through `r` lands on what `p2` freezes, seen at the read (base bb6308c2e too).
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Gm { tail op get() -> &mut Int; }
handler HG(mut h: &mut Int) for Gm { tail get() { &mut *self.h } }
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn f(r: &mut Int) -> Int { with gi = HG(r) { let q = gi.get(); with a1 = HS(q) { let p2 = a1.peek(); *r = 5; *p2 } } }
fn main() -> Int { let n = 1; f(&mut n) }
