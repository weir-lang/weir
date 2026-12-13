// corpus.md §5.M.4 R-inline-hint-before-brace ❌ PARSE (grammar) An inline hint with no clause after it, before a handler's closing `}`, is refused at the hint: it marks the clause after it

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @8
effect E { tail op get() -> Int; }
handler H for E {
    tail get() { 1 }
    #[inline]
}
fn main() -> Int { with e = H { e.get() } }
