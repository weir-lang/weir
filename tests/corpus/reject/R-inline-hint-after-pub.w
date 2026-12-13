// corpus.md §5.M.4 R-inline-hint-after-pub ❌ PARSE (grammar) An attribute between `pub` and `fn` is refused: attributes come before `pub`

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @5
pub #[inline] fn f() -> Int { 1 }
fn main() -> Int { f() }
