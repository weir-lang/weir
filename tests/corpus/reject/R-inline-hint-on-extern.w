// corpus.md §5.M.4 R-inline-hint-on-extern ❌ PARSE (grammar) An inline hint before an `extern` function is refused: its body is the interpreter's model, which a linked build replaces with the foreign function, so a hint would hold in one build and not in another

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @5
#[inline(never)]
extern "C" fn e(n: Int) -> Int { n +% 1 }
fn main() -> Int { e(1) }
