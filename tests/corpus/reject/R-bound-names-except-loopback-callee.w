// corpus.md §5.J R-bound-names-except-loopback-callee ❌ R-Residual: a function within `names except {Loopback}` hands its `Loopback` to an unlimited callee that runs `disk_unsynced`
// `Loopback` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760), which `names except {Loopback}` excludes, so `f`'s declared `lb: Loopback` is outside the limit. Unchecked, `effect-row` charges `Loopback` at `disk_unsynced` in `g`.
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
limit soft = names except {Loopback};
fn g[lb: Loopback]() -> Int { disk_unsynced[lb](0 -% 1) }
fn f[lb: Loopback]() -> Int within soft { g[lb]() }
fn main[lb: Loopback]() -> Int { f[lb]() }
//| fn f() -> Int within soft with Loopback { g() }
