// corpus.md §5.S.2 R-frozen-state-two-instances-first ❌ R-HandOut, R-Loan: the former A-frozen-state-two-instances-first, `g = G(h.peek())`, `p = g.look(); h.bump(); *p`
// `g`'s state and `p` borrow `h`'s state (decision 7805), which `h.bump()` conflicts with. Unchecked, before decision 7841 a borrow through two instances' states recorded neither (`NO_INST`, decision 7108) and the run ended with a value; since, `p` records both `g` and `h`, and its use after `h.bump()` entered `h` is receiver-loan.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut m: &mut Int) for Rd { tail peek() { &*self.m } tail bump() { *self.m = *self.m +% 1 } }
effect Pk { tail op look() -> &Int; }
handler G(r: &Int) for Pk { tail look() { &*self.r } }
fn main() -> Int { let x = 1; with h = H(&mut x) { with g = G(h.peek()) { let p = g.look(); h.bump(); *p } } }
