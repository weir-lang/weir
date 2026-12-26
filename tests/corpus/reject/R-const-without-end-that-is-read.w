// corpus.md §5.K.208 R-const-without-end-that-is-read ❌ R-Comptime: the value of `N` never ends; what reads it is told nothing more
// Found by breaking the self-hosted check: with a mutant of `silences` (reach.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Comptime @5
//~ UNCHECKED ill-formed
const N: Bool = loop {};
fn main() -> Int { N }
