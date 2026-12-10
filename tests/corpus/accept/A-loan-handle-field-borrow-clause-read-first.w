// corpus.md §5.S.2 A-loan-handle-field-borrow-clause-read-first ✅ value 6: R-loan-handle-field-borrow-clause's neighbour: `y = &self.r` read before `*self.r = 5`
// `y`'s loan of `*self` (decision 7210) is dead at the write. Value 1 + 5.
//~ OUTCOME value 6
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke { tail poke() { let y = &self.r; let x = **y; *self.r = 5; x +% *self.r } }
fn main() -> Int { let n = 1; with c = HP(&mut n) { c.poke() } }
