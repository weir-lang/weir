// corpus.md §5.J R-alias-device-builtin ❌ R-Residual: a function within `names only {Signal} ground {}` uses the root `Loopback` through a device built-in
// `Loopback` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760), which `names only {Signal}` does not hold: `f`'s declared `lb: Loopback` is outside the limit (R-Residual), as under `alias { Signal }` before effect limits (decision 5625 had dropped this line). A device built-in performs no op, so unchecked, `effect-row` fires at the built-in's own use of the capability (core.md §8.22; decision 4958).
//~ ERROR R-Residual @7
// The root's ground row `{io, block}` is outside `ground {}` too, but the supply at line 8 is not reported again: R-BoundSupply holds a supplied capability's clause row only where the limit admits its atom (clause 7; decision 6441).
//~ UNCHECKED violation effect-row
limit soft = names only {Signal} ground {};
fn f[lb: Loopback]() -> Int within soft { disk_unsynced[lb](0 -% 1) }
fn main[lb: Loopback]() -> Int { f[lb]() }
//| fn f() -> Int within soft with Loopback { disk_unsynced(0 -% 1) }
