// corpus.md §5.J R-bound-names-only-sys-callee ❌ R-Residual: a function within `names only {Signal}` hands its `Sys` to an unlimited callee that runs `sys_run`
// `Sys` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760): `names only {Signal}` does not hold it, so `f`'s declared `sy: Sys` is outside the limit (R-Residual), as `alias { Signal }` rejected it before effect limits. Unchecked, `effect-row` charges `Sys` at `sys_run` in `g`, inside `f`'s extent (core.md §8.22).
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
limit soft = names only {Signal};
fn g[sy: Sys]() -> Int { match sys_run[sy](op_cwd()) { Ok(d) => { let r = sys_run[sy](op_close(d)); 1 }, Err(e) => e } }
fn f[sy: Sys]() -> Int within soft { g[sy]() }
fn main[sy: Sys]() -> Int { f[sy]() }
//| fn f() -> Int within soft with Sys { g() }
