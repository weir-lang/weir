// corpus.md §5.J R-bound-names-only-loopback-callback ❌ R-Residual: a function within `names only {Signal}` runs a callback that runs `disk_unsynced` on the root `Loopback`
// `Loopback` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760), which `names only {Signal}` does not hold: the callback's residual names `Loopback` at the device built-in (R-Residual clause 2). Unchecked, `effect-row` charges `Loopback` there (`row_inst`).
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
limit soft = names only {Signal};
fn f(cb: fn() -> Int) -> Int within soft { cb() }
fn main[lb: Loopback]() -> Int { f(|| -> Int { disk_unsynced[lb](0 -% 1) }) }
//| fn f(cb: fn() -> Int) -> Int within soft { cb() }
