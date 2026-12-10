// corpus.md §5.S.2 R-loan-handle-field-borrow-clause-callee ❌ R-Loan: R-loan-handle-field-borrow-clause with the write made by a callee handed `&mut *self.r` (decision 7210)
// The call writes through its `&mut` operand where it points, `*self`, which ends `y`'s loan of it (`behind_loan`; R-Footprint). Unchecked, frozen-referent fires at `**y`.
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
fn set(r: &mut Int) -> Unit { *r = 5 }
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke { tail poke() { let y = &self.r; set(&mut *self.r); **y } }
fn main() -> Int { let n = 0; with c = HP(&mut n) { c.poke() } }
