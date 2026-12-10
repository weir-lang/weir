// corpus.md §5.K.203 A-foreign-root-link-shared ✅ W-Root clause 6 × R-Bound: the root's capability of a foreign effect carries its linked handler's attributes, so a `shared` `link` handler supplies a `shared` bound
// `GetLib` and its model are `shared` and stateless; the root's signature for `main`'s `p` takes `GetLib`'s attributes (`foreign_bound`), so `p` meets `twice`'s `g: Get shared`. With the effect's default attributes (exclusive) the call would be R-Bound. Value 9.
//~ OUTCOME value 9
effect Get { tail op get() -> Int; }
handler GetLib for Get link shared { tail get() { 4 } }
handler GetSim for Get model shared { tail get() { 4 } }
fn twice[g: Get shared]() -> Int { g.get() +% g.get() }
fn main[p: Get]() -> Int { twice[p]() +% 1 }
