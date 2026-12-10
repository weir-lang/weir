// corpus.md §5.G R-extern-row-helper ❌ R-Residual: a `realtime` function calls a helper that calls an extern whose declared row is `{ block }` (decision 671)
// A declared row is the extern's ambient atoms, and every code unit the divergence call graph leads from to it performs them, as `foreign` (R-NoAmbient clause 1): `helper`'s call has `block`, which `realtime` excludes. Unchecked, `effect-row` fires at the extern call inside `via` (`block`).
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
extern "C" fn grab_c(a: Int) -> Int with { block } { a }
fn helper(x: Int) -> Int { grab_c(x) }
fn via() -> Int within realtime { helper(1) }
fn main() -> Int { via() }
//| extern "C" fn grab_c(a: Int) -> Int with { block } { a }
//| fn helper(x: Int) -> Int { grab_c(x) }
//| fn via() -> Int within realtime { helper(1) }
//| fn main() -> Int { via() }
