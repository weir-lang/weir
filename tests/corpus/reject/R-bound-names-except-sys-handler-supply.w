// corpus.md §5.J R-bound-names-except-sys-handler-supply ❌ R-BoundSupply: a function within `names except {Sys}` is handed a `Go` handler whose clause runs `sys_run`
// `Sys` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760): the clause row of the `HG` supplied for `x` names `Sys`, which `names except {Sys}` excludes (R-BoundSupply), as `alias { Signal }`'s R-AliasSupply rejected it before. Unchecked, the tail clause runs inside `f`'s extent and `effect-row` charges `Sys` at `sys_run`.
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
limit soft = names except {Sys};
effect Go { tail op go() -> Int; }
handler HG[sy: Sys] for Go { tail go() { match sys_run[sy](op_cwd()) { Ok(d) => { let r = sys_run[sy](op_close(d)); 1 }, Err(e) => e } } }
fn f[x: Go]() -> Int within soft { x.go() }
fn main[sy: Sys]() -> Int { with x = HG[sy] { f[x]() } }
//| fn f() -> Int within soft with Go { go() }
