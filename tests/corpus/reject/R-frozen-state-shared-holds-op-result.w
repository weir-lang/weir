// corpus.md §5.S.2 R-frozen-state-shared-holds-op-result ❌ R-HandOut, R-Loan: a `shared` instance's state holds an exclusive instance's op result `&mut self.x` and lends `&*self.h`; the op result is written under the lent borrow
// Decision 7968's shape with the `&mut` lent out of the exclusive instance's own state rather than through an `&mut` it holds: the borrow `p2` is made through `a1`'s state into `gi`'s (`Insts` both, `Lies::Own`), in `a1`'s clause, so it is `Fresh::Own` although `a1` is `shared`, and the write through `q` meets it. Before backlog L23 item 18's narrowing the unchecked run returned the 5 written, quiet (its twin reading `*p2` before the write returns 1).
//~ ERROR R-HandOut @9
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Gm { tail op get() -> &mut Int; }
effect Pk2 { tail op peek() -> &Int; }
handler HG(mut x: Int) for Gm { tail get() { &mut self.x } }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn main() -> Int { with gi = HG(1) { let q = gi.get(); with a1 = HS(q) { let p2 = a1.peek(); *q = 5; *p2 } } }
