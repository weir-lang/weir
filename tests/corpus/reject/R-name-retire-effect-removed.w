// corpus.md §5.E R-name-retire-effect-removed ❌ W-Name: `Retire` is no prelude effect: a capability parameter of it names an unknown effect
// The retirement capability went with the built-in budget; `Budget{…}` is no type either, a parse error at its `{`. Static only.
//~ ERROR W-Name @4
fn f[r: Retire]() -> Int { 1 }
fn main() -> Int { 1 }
