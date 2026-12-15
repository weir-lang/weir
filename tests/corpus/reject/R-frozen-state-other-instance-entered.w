// corpus.md §5.S.2 R-frozen-state-other-instance-entered ❌ R-HandOut, R-Loan: `w = h.get()` and `p = h.peek()`, both lent through `h`'s state; a clause of a second instance `o` of the same handler is entered, then `*w = 5` writes `x` and `*p` reads it
// The write through `w` ends `p`'s loan of `x` (R-Loan). Unchecked, `p` freezes `x` until `h` enters a clause (decision 7105); `o.bump()` enters `o`, not `h`, so `*p` met the write: frozen-referent, until decision 7840, since which `*w = 5`, a borrow made through `h`'s state used after `h.peek()` entered `h`, is receiver-loan first. R-frozen-state-other-instance-entered-direct-write keeps the frozen-referent form (decision 7843).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op get() -> &mut Int; tail op bump() -> Unit; }
handler S(mut m: &mut Int) for Rd { tail peek() { &*self.m } tail get() { &mut *self.m } tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int { let y = 7; let x = 1; with o = S(&mut y) { with h = S(&mut x) { let w = h.get(); let p = h.peek(); o.bump(); *w = 5; *p } } }
