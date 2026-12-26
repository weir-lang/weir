// corpus.md §5.K.208 R-root-without-a-handler-hides-its-body ❌ W-Root: `main` asks for a capability no root supplies, and nothing is told of its body, which is no `Int`
// Found by breaking the self-hosted check: with a mutant of `function` (items.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Root @5
//~ UNCHECKED ill-formed
fn main[t: Avx2]() -> Int {}
