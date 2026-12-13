// corpus.md §5.M.4 R-inline-hint-at-end ❌ PARSE (grammar) An inline hint at the end of the file is refused at the hint: it marks the function after it, and none follows

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @6
fn main() -> Int { 0 }
#[inline(never)]
