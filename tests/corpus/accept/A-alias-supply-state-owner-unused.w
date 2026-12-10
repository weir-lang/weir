// corpus.md §5.J A-alias-supply-state-owner-unused ✅ a handler whose state holds an arena over the root `Alloc` that its clause does not use is supplied to a `realtime` function
// Only what the clauses run is carried: the instance's clause row is empty, so `realtime` holds it (R-BoundSupply clause 2; decision 5061). Value 1.
//~ OUTCOME value 1
effect Bump { tail op bump() -> Int; }
handler K(o: Arena) for Bump { tail bump() { 1 } }
fn g[b: Bump]() -> Int within realtime { b.bump() }
fn main[al: Alloc]() -> Int {
    with k = K(arena[al]()) { g[k]() }
}
