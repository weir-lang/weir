// corpus.md §5.S.2 R-frozen-state-held-mut-reborrow ❌ R-Loan: in one clause, a shared reborrow `s = &*self.r` through the `&mut n` a field of the handler's state holds, read after a write through `*self.r`
// `s` is a loan of `*self` at a path no loan knows (R-Loan clause 14, decision 1460), which the write through the field's `&mut` ends. Unchecked, `s` was made through the state of the instance (`Past::State`) and no clause of it was entered before `*s`, so it freezes `n` from its making (decision 7105) and the read meets the write. Another clause's write would not be seen (A-frozen-shared-state-written-through-field, R-Loan clause 4).
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke { tail poke() { let s = &*self.r; *self.r = 5; *s } }
fn main() -> Int { let n = 0; with c = HP(&mut n) { c.poke() } }
