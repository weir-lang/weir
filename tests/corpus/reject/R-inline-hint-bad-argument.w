// corpus.md §5.M.4 R-inline-hint-bad-argument ❌ PARSE (grammar) An inline hint's argument is `always` or `never`; any other is refused, with the three forms in the message

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @5
#[inline(sometimes)]
fn f() -> Int { 0 }
fn main() -> Int { f() }
