// corpus.md §5.S.7 R-mut-copy-param-instance-write ❌ R-HandOut, R-Loan: an instance built on the `&mut` parameter `r` lends `p = a.peek()`, and `*r = 5` writes through `r` while `p` lives (the first witness of decision 7810) (decision 7940)
// The constructor argument `r` is a copy of the parameter, so it is the reborrow `&mut *r` (R-Loan clause 14, design decision 86): `a`'s state holds that loan, `p` borrows the state, and the write through `r` ends it. Before decision 7940 the copy took no loan and the parameter's referent was lent by none, so `p` held no loan the write could end. Unchecked, the read of `*p` after the write is frozen-referent.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { with a = HS(r) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
