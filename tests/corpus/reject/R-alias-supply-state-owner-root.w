// corpus.md §5.J R-alias-supply-state-owner-root ❌ R-BoundSupply: a handler whose state holds an arena over the root `Alloc` (row `{block}`) is supplied to a `realtime` function whose op runs the clause that allocates through it
// The arena carries its backing into the instance, so the instance's clause row has the backing's atom and row, `{Alloc, block}` (R-BoundSupply clause 2; decision 5061). Unchecked, `effect-row` fires at the clause's allocation.
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
struct Q: forget copy { x: Int }
effect Bump { tail op bump() -> Int; }
handler K(o: Arena) for Bump { tail bump() { let q = alloc_ref(self.o, Q { x: 1 }); q.x } }
fn g[b: Bump]() -> Int within realtime { b.bump() }
fn main[al: Alloc]() -> Int {
    with k = K(arena[al]()) { g[k]() }
}
