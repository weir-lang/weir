// corpus.md §5.M.4 R-inline-hint-on-struct ❌ PARSE (grammar) An inline hint before a `struct` is refused: a hint marks a function or a handler clause, the units native code calls

// The message names the item and says to remove the hint.
//~ PARSE @5
#[inline]
struct S: forget { x: Int }
fn main() -> Int { let s = S { x: 1 }; s.x }
