// corpus.md §5.V R-terminal-generic-never ❌ R-TypeBound, R-Conform
// `!` cannot instantiate a type parameter (R-TypeBound), and a `terminal` clause returning a generic call's result cannot use `T = !` to make a returning call look divergent (R-Conform; terminal-return monitor).
//~ ERROR R-Conform @8
//~ ERROR R-TypeBound @8
//~ UNCHECKED violation terminal-return
effect Die { terminal op die() -> !; }
fn id<T: copy>(x: Int) -> T { loop {} }
handler Bad for Die { terminal die() { if false { id<!>(1) } else { () } } }
fn main() -> Unit { with d = Bad { d.die() } }
