// corpus.md §5.S.2 R-frozen-state-reborrow-through-state-borrow ❌ R-HandOut, R-Loan: `p = h.peek()` lends `&self.m`, a borrow of `h`'s state, which holds the `&mut x`; `s = &**p` reborrows `x` through it, `*w = 5` writes `x` through `w = h.get()`, and `*s` reads it
// The write through `w` ends `s`'s loan (R-Loan). Unchecked, `s`'s walk passes `h`'s state twice, through `p`, a borrow of it, and into it at `p`'s place: one instance, so `s` records `h` (`merge`) and, no clause of `h` entered since, freezes `x` from its making: frozen-referent at `*s`, until decision 7840, since which `*w = 5`, a borrow made through `h`'s state used after `h.peek()` entered `h`, is receiver-loan first. R-frozen-state-reborrow-through-state-borrow-direct-write keeps the frozen-referent form (decision 7843).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &&mut Int; tail op get() -> &mut Int; }
handler S(mut m: &mut Int) for Rd { tail peek() { &self.m } tail get() { &mut *self.m } }
fn main() -> Int { let x = 1; with h = S(&mut x) { let w = h.get(); let p = h.peek(); let s = &**p; *w = 5; *s } }
