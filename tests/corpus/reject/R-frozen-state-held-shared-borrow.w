// corpus.md §5.S.2 R-frozen-state-held-shared-borrow ❌ R-Loan: `g`'s state holds `&x`, made outside it; `p = g.peek()` lends `&*self.r`, a clause of `g` is entered, `x` is written, and `*p` reads it
// The write to `x` ends the loans of it that `g`'s state and `p` hold (R-Loan). Unchecked, `p`'s walk left `g`'s state through a shared borrow made outside it, which no clause of `g` can write through: `Zone::through` drops the instance past a non-writing reference, so `p` records none, freezes `x` from its making as any reborrow of `&x` does, and `*p` meets the write after `g.tick()`: frozen-referent. Kills `src/interp/place.rs:353:18: replace match guard a.write with true in Zone::through` (decision 7259), under which `p` recorded `g`, whose entry ended its freeze: `value 5`. An `&mut` made outside and held there keeps the instance (A-frozen-state-two-instances-through).
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; tail op tick() -> Unit; }
handler G(r: &Int) for Rd { tail peek() { &*self.r } tail tick() { } }
fn main() -> Int { let x = 1; with g = G(&x) { let p = g.peek(); g.tick(); x = 5; *p } }
