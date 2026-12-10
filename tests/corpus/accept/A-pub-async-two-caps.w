// corpus.md §5.P.3 A-pub-async-two-caps ✅ `pub fn f[io: Io, l: Lg]() -> Unit { l.log("a"); io.readable(); l.log("b") }` keeps two exclusive tokens live across each other's ops; neither op is a migration point under the `pub` default, and `LocalExecutor` satisfies it

// Value `()`, trace `a, b`. `f` keeps the exclusive `l` and `io` live across each other's ops; its undeclared bounds do not migrate (decision 140), so neither op is a migration point and `LocalExecutor` satisfies them.
//~ OUTCOME value ()
//~ TRACE a, b
effect Lg { tail op log(m: Str) -> Unit; }
handler L for Lg { tail log(m: Str) { event(m) } }
pub fn f[io: Io, l: Lg]() -> Unit { l.log("a"); io.readable(); l.log("b") }
fn main() -> Unit { with io = LocalExecutor { with l = L { f[io, l]() } } }
