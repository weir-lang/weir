// corpus.md §5.S.2 R-frozen-state-shared-lends-op-result ❌ R-HandOut, R-Loan: decision 7968's witness: a `shared` instance holds an exclusive instance's op result `&mut *self.h` and lends `&*self.h`; the op result is written under the lent borrow
// The borrow `p2` is made through `a1`'s state and the `&mut` it holds, which `gi`'s clause made through its own state's `&mut` into `n` (`Lies::Open`): fresh, it freezes `n` as a borrow made outside every handle does, so the write through `q` is seen at the read. Decision 7968 found the unchecked run returning the 5 written, quiet; at this case's base (bb6308c2e) frozen-referent already reports it, and this case pins that.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Gm { tail op get() -> &mut Int; }
handler HG(mut h: &mut Int) for Gm { tail get() { &mut *self.h } }
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn main() -> Int { let n = 1; let r = &mut n; with gi = HG(r) { let q = gi.get(); with a1 = HS(q) { let p2 = a1.peek(); *q = 5; *p2 } } }
