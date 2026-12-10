// corpus.md §5.J R-bound-names-only-opless-program-effect ❌ R-Residual: a `pub` function within `names only {Signal}` reserves a capability of `Marker`, a program effect that declares no op
// `Marker` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760): a program's `effect E {}` is named as the prelude's op-less effects are, so `names only {Signal}` does not hold it. The alias system's R-Residual clause 5 admitted any program effect with no S op (effect-bounds.md §1, objection 2). No built-in takes a `Marker`, so nothing runs that a monitor could charge.
//~ ERROR R-Residual @6
effect Marker { }
limit soft = names only {Signal};
pub fn f[reserve m: Marker]() -> Int within soft { 1 }
fn main() -> Int { 1 }
//| pub fn f() -> Int within soft with reserve Marker { 1 }
