// corpus.md §5.T R-terminal-match-arm-returns ❌ R-Conform
//~ ERROR R-Conform @7
//~ UNCHECKED violation terminal-return
enum E: forget { A, B }
effect Die { terminal op die(e: E) -> !; }
handler Fail[p: Process] for Die {
    terminal die(e: E) { match e { A => p.abort(), B => () } }
}
fn main[p: Process]() -> Int {
    with f = Fail[p] { f.die(B) }
}
