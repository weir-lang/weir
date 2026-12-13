// corpus.md §5.M.4 R-inline-hint-on-canon ❌ PARSE (grammar) An inline hint before a `canon` declaration is refused: a hint marks a function or a handler clause, the units native code calls

// The message names the item and says to remove the hint.
//~ PARSE @7
effect Show<T> { tail op show(x: T) -> Int; }
handler ShowInt for Show<Int> { tail show(x: Int) { x } }
#[inline]
canon Show<Int> = ShowInt;
fn main() -> Int { 0 }
