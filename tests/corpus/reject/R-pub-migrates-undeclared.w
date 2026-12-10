// corpus.md §5.P.3 R-pub-migrates-undeclared ❌ R-Bound

// A-pub-async-two-caps's `f` supplied `WorkStealing`: the `pub` default `any` excludes a migrating executor, and the diagnostic says `io` may declare `migrates`. Unchecked, `l` is used on another thread (migration monitor). A-pub-async-two-caps's `f` supplied `WorkStealing`, which migrates: the `pub` default `any` excludes it (decision 140). Unchecked, `l`, exclusive, is used on another thread.
//~ ERROR R-Bound @9
//~ UNCHECKED violation migration
effect Lg { tail op log(m: Str) -> Unit; }
handler L(tag: Int) for Lg { tail log(m: Str) { event(m) } }
pub fn f[io: Io, l: Lg]() -> Unit { l.log("a"); io.readable(); l.log("b") }
fn main() -> Unit { with l = L(0) { with io = WorkStealing { f[io, l]() } } }
