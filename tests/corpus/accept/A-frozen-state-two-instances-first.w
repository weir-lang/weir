// corpus.md §5.S.2 A-frozen-state-two-instances-first ✅ value 2: `h.bump()` before `g = G(h.peek())`, then `p = g.look(); *p`: `g`'s state holds the `&x` that `h.peek()` lent through `h`'s state
// Rewritten by decision 7805: `g`'s state and `p` borrow `h`'s state, so `h.bump()` inside `g`'s `with` is R-Loan (R-frozen-state-two-instances-first keeps the former program). Bumped first, `*p` reads 2.
//~ OUTCOME value 2
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut m: &mut Int) for Rd { tail peek() { &*self.m } tail bump() { *self.m = *self.m +% 1 } }
effect Pk { tail op look() -> &Int; }
handler G(r: &Int) for Pk { tail look() { &*self.r } }
fn main() -> Int { let x = 1; with h = H(&mut x) { h.bump(); with g = G(h.peek()) { let p = g.look(); *p } } }
