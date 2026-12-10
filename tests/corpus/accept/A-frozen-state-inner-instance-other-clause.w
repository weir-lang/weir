// corpus.md §5.S.2 A-frozen-state-inner-instance-other-clause ✅ value 2: `h.bump(); let p = h.peek(); *p` with an exclusive `h` lending `&*self.m`, inside a `with` of a second instance `o` of the same handler: the result is taken after the other clause writes
// Rewritten by decision 7805: `p` borrows `h`'s state, so `h.bump()` while it lives is R-Loan (R-frozen-state-inner-instance-other-clause, which keeps the former program and its mutant kills). Taken after `bump`, `p` reads the 2 it wrote.
//~ OUTCOME value 2
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(mut m: &mut Int) for Rd { tail peek() { &*self.m } tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int { let y = 7; let x = 1; with o = S(&mut y) { with h = S(&mut x) { h.bump(); let p = h.peek(); *p } } }
