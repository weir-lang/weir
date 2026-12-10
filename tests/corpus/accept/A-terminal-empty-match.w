// corpus.md §5.T A-terminal-empty-match ✅ An empty `match` on an empty enum has type `!` and satisfies a `terminal` clause's body type
//~ OUTCOME value 0
enum Void: forget {}
effect Die { terminal op die(v: Void) -> !; }
handler Fail for Die {
    terminal die(v: Void) { match v {} }
}
fn main() -> Int {
    with f = Fail { 0 }
}
