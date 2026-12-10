// corpus.md §5.J A-bound-names-except-later ✅ `names except {Log}` admits `Metrics`, an effect the limit does not name, declared after it
// An `Except` name set is open (effect-bounds.md §7): an effect declared later is admitted, and the quiet `M`'s clause row `{}` is within the limit (R-BoundSupply).
//~ OUTCOME value 1
limit nolog = names except {Log};
effect Log { tail op log(s: Str) -> Unit; }
effect Metrics { tail op count() -> Unit; }
handler M for Metrics { tail count() { () } }
fn f[m: Metrics]() -> Int within nolog { m.count(); 1 }
fn main() -> Int { with m = M { f[m]() } }
