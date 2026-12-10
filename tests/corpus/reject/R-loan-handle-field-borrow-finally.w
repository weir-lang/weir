// corpus.md §5.S.2 R-loan-handle-field-borrow-finally ❌ R-Loan: in `finally`, `y = &self.r`, `*self.r = 5`, then `**y` reads `n` (hole, decision 7210; the MonitorHandles stream's `finally-field-borrow.w`, G9's `l-finally`)
// In `finally` the field `self.r` is a node of its own (`own_self_fields`), whose origins `borrow_target` follows for the write; `y`'s loan of the field's place holds nothing there, its loan of what `self.r` points to (`behind_loan`) does, and the write ends it. Unchecked, frozen-referent fires at `**y` (decision 7107).
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke { tail poke() { 0 } finally { let y = &self.r; *self.r = 5; let z = **y; } }
fn main() -> Int { let n = 0; with c = HP(&mut n) { c.poke() } }
