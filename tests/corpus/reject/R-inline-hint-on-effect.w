// corpus.md §5.M.4 R-inline-hint-on-effect ❌ PARSE (grammar) An inline hint before an `effect` is refused: a hint marks a function or a handler clause, the units native code calls

// The message names the item and says to remove the hint.
//~ PARSE @5
#[inline(never)]
effect E { tail op get() -> Int; }
fn main() -> Int { 0 }
