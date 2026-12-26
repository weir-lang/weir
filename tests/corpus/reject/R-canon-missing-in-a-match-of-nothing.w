// corpus.md §5.K.208 R-canon-missing-in-a-match-of-nothing ❌ R-Canon: no `canon` declares a handler of `Iter`, so it is no trait; the `match` on what that `with` answers has no type to be exhaustive for, and is told nothing
// Found by breaking the self-hosted check: with a mutant of `subject` (control.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Canon @6
//~ UNCHECKED ill-formed
struct Count: destruct {}
fn main() -> Int { match with h = canon Iter<Count, Bool> {} {} }
