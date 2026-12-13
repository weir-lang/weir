// corpus.md §5.M.4 R-inline-hint-on-finally ❌ PARSE (grammar) An inline hint before a handler's `finally` block is refused: a hint marks a clause

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @8
effect E { tail op get() -> Int; }
handler H for E {
    tail get() { 1 }
    #[inline]
    finally { () }
}
fn main() -> Int { with e = H { e.get() } }
