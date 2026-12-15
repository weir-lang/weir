// corpus.md §5.S.2 R-frozen-state-two-instances-through ❌ R-HandOut, R-Loan: the former A-frozen-state-two-instances-through, `g = S(h.get())`, `p = g.peek(); g.bump(); *p`
// `p` borrows `g`'s state (decision 7805), which `g.bump()` conflicts with. Unchecked, before decision 7841 the run ended with a value: `p`'s walk passed two instances' states (`NO_INST`, decision 7108); since, `p` records both `h` and `g`, and its use after `g.bump()` entered `g` is receiver-loan.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(mut r: &mut Int) for Rd { tail peek() { &*self.r } tail bump() { *self.r = *self.r +% 1 } }
fn main() -> Int { let x = 1; with h = H(&mut x) { with g = S(h.get()) { let p = g.peek(); g.bump(); *p } } }
