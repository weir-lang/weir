// corpus.md §5.K.208 A-bound-foreign-effect-at-the-root-of-shared-portable ✅ R-Bound: `main`'s foreign `Get` is supplied where a `shared portable` one is asked, as its `link` and `model` handlers are both shared (value 9)
// Found by breaking the self-hosted check: with a mutant of `foreign_is` (supply.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 9
effect Get { tail op get() -> Int; }
handler GetLib for Get link shared { tail get() { 4 } }
handler GetSim for Get model shared { tail get() { 4 } }
fn twice[g: Get shared portable]() -> Int { g.get() +% g.get() }
fn main[p: Get]() -> Int { twice[p]() +% 1 }
