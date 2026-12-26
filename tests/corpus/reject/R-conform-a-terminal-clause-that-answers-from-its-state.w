// corpus.md §5.K.208 R-conform-a-terminal-clause-that-answers-from-its-state ❌ R-Conform: `peek` is declared `tail` and its clause is `terminal`
// Found by breaking the self-hosted check: with a mutant of `takes` (nodes.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @6
//~ UNCHECKED outcome
effect Rd { tail op peek() -> &mut Int; }
handler G(r: &Int) for Rd { terminal peek() { &*self.r } }
fn main() -> Int { 0 }
