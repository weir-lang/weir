// corpus.md §5.S.2 R-loan-handle-field-borrow-clause ❌ R-Loan: in a clause, `y = &self.r` borrows a field of the handler's state holding the `&mut n` its constructor took, `*self.r = 5` writes through it, then `**y` reads `n` (hole, decision 7210; the MonitorHandles stream's `clause-field-borrow.w`, G9's `l-clause-self`)
// Handler state is storage apart from what its fields borrow (decision 1460), so the loan of `self.r` alone holds nothing the write lands on. A shared borrow of storage no loan freezes against its `&mut`s reborrows what they point to (R-Loan clause 17, `behind_loan`): `y` also takes a shared loan of `*self`, where `borrow_target` resolves the write, and the write ends it. Unchecked, `y` was made of the instance's state and no clause of it was entered before `**y`, so it freezes `n` (decision 7107).
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke { tail poke() { let y = &self.r; *self.r = 5; **y } }
fn main() -> Int { let n = 0; with c = HP(&mut n) { c.poke() } }
