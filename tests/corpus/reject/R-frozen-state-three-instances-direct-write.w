// corpus.md §5.S.2 R-frozen-state-three-instances-direct-write ❌ R-HandOut, R-Loan: `p = c.peek()` reborrows `x` through three instances' states (`c = S(b.get())`, `b = H(a.get())`, `a = H(&mut x)`); `x = 5`, then `*p`
// The borrow records `c`, `b` and `a` (`Insts` interned past two, backlog L23 item 9), none of which enters a clause after it, all exclusive: it is fresh and freezes `x`, so frozen-referent reports the read. Before, a walk past three states recorded none and the run read the 5 (its twin reading `*p` first, A-frozen-state-three-instances-read-first, returns 1).
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op put() -> &mut Int; }
handler S(mut r: &mut Int) for Rd { tail peek() { &*self.r } tail put() { &mut *self.r } }
fn main() -> Int { let x = 1; with a = H(&mut x) { with b = H(a.get()) { with c = S(b.get()) { let p = c.peek(); x = 5; *p } } } }
