// corpus.md §5.M.4 R-inline-hint-on-const ❌ PARSE (grammar) An inline hint before a `const` is refused: a hint marks a function or a handler clause, the units native code calls

// The message names the item and says to remove the hint.
//~ PARSE @5
#[inline]
const N: Int = 1;
fn main() -> Int { N }
