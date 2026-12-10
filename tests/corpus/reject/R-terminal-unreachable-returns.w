// corpus.md §5.P.2 R-terminal-unreachable-returns ❌ R-Conform

// `handler Back for Die { terminal die() { event("back") } }` is never installed and still checked: its `terminal` clause can return. A handler never installed is still checked once: its `terminal` clause can return (R-Conform).
//~ ERROR R-Conform @6
effect Die { terminal op die() -> !; }
handler Back for Die { terminal die() { event("back") } }
fn main() -> Int { 1 }
