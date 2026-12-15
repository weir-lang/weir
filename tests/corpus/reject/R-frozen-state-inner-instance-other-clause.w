// corpus.md §5.S.2 R-frozen-state-inner-instance-other-clause ❌ R-HandOut, R-Loan: the former A-frozen-state-inner-instance-other-clause, `p = h.peek(); h.bump(); *p` under an outer instance `o`
// Accepted before decision 7805, by R-Loan clause 4's former reading (another clause may write under a shared borrow made through the state); `h.bump()` now conflicts with `p`, a borrow of `h`'s state. Unchecked, before decision 7840 `p` froze `x` only until `h` entered a clause (decision 7105), so the run ended with a value; since, `p`, a borrow made through `h`'s state used after `h.bump()` entered another of its clauses, is receiver-loan. Tying `p` to the outer instance `o` instead (an `inst_id` or `merge` mutant, decision 7259) leaves it fresh across `bump`, and `*p` is frozen-referent.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(mut m: &mut Int) for Rd { tail peek() { &*self.m } tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int { let y = 7; let x = 1; with o = S(&mut y) { with h = S(&mut x) { let p = h.peek(); h.bump(); *p } } }
