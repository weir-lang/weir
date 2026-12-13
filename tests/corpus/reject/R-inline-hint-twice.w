// corpus.md §5.M.4 R-inline-hint-twice ❌ PARSE (grammar) A second inline hint on one function is refused, the same form or another: an item takes several attributes, each kind once

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @6
#[inline]
#[inline(never)]
fn f() -> Int { 0 }
fn main() -> Int { f() }
