// corpus.md §5.G R-extern-row-helper-deep ❌ R-Residual: a `realtime` function reaches an extern whose declared row is `{ block }` two calls deep (decision 671)
// The extern's declared atoms propagate through every call-graph edge, as `foreign` does (R-NoAmbient clause 1): `outer` reaches `grab_c` through `inner`, so its call has `block`. Unchecked, `effect-row` fires at the extern call inside `via` (`block`).
//~ ERROR R-Residual @8
//~ UNCHECKED violation effect-row
extern "C" fn grab_c(a: Int) -> Int with { block } { a }
fn inner(x: Int) -> Int { grab_c(x) }
fn outer(x: Int) -> Int { inner(x) }
fn via() -> Int within realtime { outer(1) }
fn main() -> Int { via() }
//| extern "C" fn grab_c(a: Int) -> Int with { block } { a }
//| fn inner(x: Int) -> Int { grab_c(x) }
//| fn outer(x: Int) -> Int { inner(x) }
//| fn via() -> Int within realtime { outer(1) }
//| fn main() -> Int { via() }
