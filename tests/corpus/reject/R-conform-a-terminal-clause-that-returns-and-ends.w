// corpus.md §5.K.208 R-conform-a-terminal-clause-that-returns-and-ends ❌ R-Conform: a `terminal` clause returns, and its end is reached too
// Found by breaking the self-hosted check: with a mutant of `clause` (install.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @7
//~ ERROR R-Conform @8
//~ UNCHECKED outcome
handler Quiet for Panic {
    terminal panic(m: Str) {
        return
    }
}
fn main() -> Int { 0 }
