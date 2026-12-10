// corpus.md §5.J R-bound-names-except-sys-callback ❌ R-Residual: a function within `names except {Sys}` runs a callback that runs `sys_run`
// `Sys` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760), which `names except {Sys}` excludes: the callback `f` runs is held within `f`'s limit (R-Residual clause 2) and its residual names `Sys` at `sys_run`. Unchecked, `effect-row` charges `Sys` there.
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
limit soft = names except {Sys};
fn f(cb: fn() -> Int) -> Int within soft { cb() }
fn main[sy: Sys]() -> Int { f(|| -> Int { match sys_run[sy](op_cwd()) { Ok(d) => { let r = sys_run[sy](op_close(d)); 1 }, Err(e) => e } }) }
//| fn f(cb: fn() -> Int) -> Int within soft { cb() }
