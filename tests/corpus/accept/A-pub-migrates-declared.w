// corpus.md §5.P.3 A-pub-migrates-declared ✅ `pub fn f[io: Io migrates, l: Lg portable]` opts in; `l` is held across `io.readable()`, so it declares `portable` (R-ShareCap), and `WorkStealing` with a `shared` `L` satisfies both

// Value `()`, trace `a, b`. `f` opts in with `io: Io migrates`; the token held across `io.readable()` must then move with the task, so `l` declares `portable` (R-ShareCap), and `WorkStealing` with a `shared` `L` satisfies both (decision 140).
//~ OUTCOME value ()
//~ TRACE a, b
effect Lg { tail op log(m: Str) -> Unit; }
handler L for Lg shared { tail log(m: Str) { event(m) } }
pub fn f[io: Io migrates, l: Lg portable]() -> Unit { l.log("a"); io.readable(); l.log("b") }
fn main() -> Unit { with l = L { with io = WorkStealing { f[io, l]() } } }
