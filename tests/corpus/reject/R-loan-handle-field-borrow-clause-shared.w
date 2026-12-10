// corpus.md §5.S.2 R-loan-handle-field-borrow-clause-shared ❌ R-Loan, W-Type, R-SharedState: R-loan-handle-field-borrow-clause in a `shared` handler: `y = &self.r`, `*self.r = 5`, `**y` in one clause (hole, decision 7210; the MonitorHandles stream's `clause-field-borrow-shared.w`)
// R-Loan clause 4 lets a `shared` receiver's state change under a borrow of it in another clause, never what its `&mut` fields point to in this one: `y`'s loan of `*self` is ended by the write as under an exclusive receiver (`unfrozen_state` exempts only the exclusive loans a shared borrow of state would end). Unchecked, frozen-referent fires at `**y` (decision 7107).
//~ ERROR R-Loan @8
//~ ERROR R-SharedState @8
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke shared { tail poke() { let y = &self.r; *self.r = 5; **y } }
fn main() -> Int { let n = 0; with c = HP(&mut n) { c.poke() } }
