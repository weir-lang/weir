// corpus.md §5.K.208 R-const-of-a-borrow-type-hides-its-uses ❌ W-Const: a `&Int` is no type of a `const`; `main`, which answers it as an `Int`, is told nothing, since the `const` has no value
// Found by breaking the self-hosted check: with a mutant of `reach` (reach.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Const @5
//~ UNCHECKED ill-formed
const N: &Int = loop {};
fn main() -> Int { N }
