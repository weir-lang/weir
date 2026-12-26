// corpus.md §5.K.208 R-kinds-a-copy-struct-that-is-destruct-told-at-its-name ❌ R-Kinds: `C` is both `destruct` and `copy`, told where `C` is declared and not at the item before it
// Found by breaking the self-hosted check: with a mutant of `structure` (items.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Kinds @6
//~ UNCHECKED outcome
fn before() -> Int { 1 }
struct C: destruct copy {}
fn main() -> Int { before() }
