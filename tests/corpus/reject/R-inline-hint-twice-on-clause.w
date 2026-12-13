// corpus.md §5.M.4 R-inline-hint-twice-on-clause ❌ PARSE (grammar) A second inline hint on one handler clause is refused, as on a function

// The message says what is wrong and what to write (tests/cli.rs pins each text).
//~ PARSE @8
effect E { tail op get() -> Int; }
handler H for E {
    #[inline(always)]
    #[inline(always)]
    tail get() { 1 }
}
fn main() -> Int { with e = H { e.get() } }
