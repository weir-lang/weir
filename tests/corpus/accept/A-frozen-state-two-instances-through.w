// corpus.md §5.S.2 A-frozen-state-two-instances-through ✅ value 2: `g`'s state holds the `&mut x` that `h.get()` lent through `h`'s state; `g.bump()` writes `*self.r`, then `p = g.peek()` lends `&*self.r` and `*p` reads it
// Rewritten by decision 7805: `p` borrows `g`'s state, so `g.bump()` while it lives is R-Loan (R-frozen-state-two-instances-through keeps the former program and its mutant kills). Taken after `bump`, `p` reads 2.
//~ OUTCOME value 2
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(mut r: &mut Int) for Rd { tail peek() { &*self.r } tail bump() { *self.r = *self.r +% 1 } }
fn main() -> Int { let x = 1; with h = H(&mut x) { with g = S(h.get()) { g.bump(); let p = g.peek(); *p } } }
