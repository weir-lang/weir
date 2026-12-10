// corpus.md §5.J R-residual-state-owner-installed ❌ R-Residual: a function within an alias excluding `Alloc` installs a handler over an arena it was handed, whose clause allocates through it
// What the state carries is part of the instance's ctor row, so the `with`'s effect has the arena's `Alloc` (R-Residual clause 1; decision 5061). Unchecked, `effect-row` fires at the clause's allocation.
//~ ERROR R-Residual @9
//~ UNCHECKED violation effect-row
limit soft = names only {Signal} ground {};
struct Q: forget copy { x: Int }
effect Bump { tail op bump() -> Int; }
handler K(o: Arena) for Bump { tail bump() { let q = alloc_ref(self.o, Q { x: 1 }); q.x } }
fn g(o: Arena) -> Int within soft { with k = K(o) { k.bump() } }
fn main[al: Alloc]() -> Int { g(arena[al]()) }
