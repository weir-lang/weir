// corpus.md §5.J R-alias-supply-state-owner-unseen ❌ R-BoundSupply: an unlimited function installs a handler over an arena it was handed and supplies it to a function within `{ Bump, Alloc }`
// The instance carries a backing `f` does not see, and nothing holds `f` within `soft`, so `main`'s call of `f` holds no row of it (R-BoundSupply clause 4; decision 5061). Unchecked, `effect-row` fires at the root's `block`.
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
limit soft = names only {Bump, Alloc} ground {};
struct Q: forget copy { x: Int }
effect Bump { tail op bump() -> Int; }
handler K(o: Arena) for Bump { tail bump() { let q = alloc_ref(self.o, Q { x: 1 }); q.x } }
fn g[b: Bump]() -> Int within soft { b.bump() }
fn f(o: Arena) -> Int { with k = K(o) { g[k]() } }
fn main[al: Alloc]() -> Int { f(arena[al]()) }
