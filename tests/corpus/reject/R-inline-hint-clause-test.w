// corpus.md §5.M.4 R-inline-hint-clause-test ❌ PARSE (grammar) A handler clause takes no attribute but an inline hint: `#[test]` before one is refused

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @7
effect E { tail op get() -> Int; }
handler H for E {
    #[test]
    tail get() { 1 }
}
fn main() -> Int { with e = H { e.get() } }
