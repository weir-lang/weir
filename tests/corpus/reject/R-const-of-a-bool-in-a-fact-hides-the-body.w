// corpus.md §5.K.208 R-const-of-a-bool-in-a-fact-hides-the-body ❌ W-Const: a fact names a `const` that is a `Bool`; the function whose fact it is has a body of the wrong type, and nothing more is told of it
// Found by breaking the self-hosted check: with a mutant of `Listed.term` (reach.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Const @6
//~ UNCHECKED outcome
const FLAG: Bool = true;
fn g(i: usize) -> usize requires i < FLAG {}
fn main() -> usize { 0 }
