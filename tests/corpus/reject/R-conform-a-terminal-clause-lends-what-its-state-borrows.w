// corpus.md §5.K.208 R-conform-a-terminal-clause-lends-what-its-state-borrows ❌ R-Conform: `peek` is a `tail` op and its clause `terminal`; that the clause answers a reborrow of a shared borrow in its state is no hand-out of the state
// Found by breaking the self-hosted check: with a mutant of `is_frozen` (path.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @6
//~ UNCHECKED outcome
effect Rd { tail op peek() -> &Int; }
handler G(r: &Int) for Rd { terminal peek() { &*self.r } }
fn main() -> Int { 0 }
