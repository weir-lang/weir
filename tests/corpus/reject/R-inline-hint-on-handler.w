// corpus.md §5.M.4 R-inline-hint-on-handler ❌ PARSE (grammar) An inline hint before a `handler` item (a hint goes on each clause) is refused: a hint marks a function or a handler clause, the units native code calls

// The message names the item and says to remove the hint.
//~ PARSE @6
effect E { tail op get() -> Int; }
#[inline]
handler H for E { tail get() { 1 } }
fn main() -> Int { with e = H { e.get() } }
