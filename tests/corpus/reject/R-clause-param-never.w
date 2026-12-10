// corpus.md §5.L.17 R-clause-param-never ❌ W-Type
// A clause parameter typed `!` does not admit its op's `E`: `!` stands for a type only where a value is read, so `die`'s body is not unreachable (hole H14)
//~ ERROR W-Type @8
//~ UNCHECKED violation terminal-return
enum E: forget { A, B }
effect Die { terminal op die(e: E) -> !; }
handler Fail[p: Process] for Die {
    terminal die(e: !) { match e { A => p.abort(), B => () } }
}
fn main[p: Process]() -> Int {
    with f = Fail[p] { f.die(B) }
}
