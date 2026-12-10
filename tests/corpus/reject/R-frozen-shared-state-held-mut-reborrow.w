// corpus.md §5.S.2 R-frozen-shared-state-held-mut-reborrow ❌ R-Loan, W-Type: R-frozen-state-held-mut-reborrow in a `shared` handler's clause
// A `shared` receiver lets another use of the instance write what its state reaches under a shared borrow of it (R-Loan clause 4), but within one clause the write through `*self.r` still ends `s`'s loan (clauses 14 and 15); unchecked, no clause of the instance was entered since `s` was made, so frozen-referent fires (decision 7105).
//~ ERROR R-Loan @7
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke shared { tail poke() { let s = &*self.r; *self.r = 5; *s } }
fn main() -> Int { let n = 0; with c = HP(&mut n) { c.poke() } }
