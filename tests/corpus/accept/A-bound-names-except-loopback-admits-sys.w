// corpus.md §5.J A-bound-names-except-loopback-admits-sys ✅ a function within `names except {Loopback}` runs `sys_run` and a handler whose clause runs it
// `names except {Loopback}` excludes only `Loopback`'s one op (decision 5760): `Sys`, another op-less effect, is admitted, by name at `sys_run` and in the clause row of the `HG` supplied for `x` (R-BoundSupply).
//~ OUTCOME value 1
limit soft = names except {Loopback};
effect Go { tail op go() -> Int; }
handler HG[sy: Sys] for Go { tail go() { match sys_run[sy](op_cwd()) { Ok(d) => { let r = sys_run[sy](op_close(d)); 1 }, Err(e) => e } } }
fn f[x: Go]() -> Int within soft { x.go() }
fn main[sy: Sys]() -> Int { with x = HG[sy] { f[x]() } }
//| fn f() -> Int within soft with Go { go() }
