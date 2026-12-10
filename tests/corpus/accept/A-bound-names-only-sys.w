// corpus.md §5.J A-bound-names-only-sys ✅ a function within `names only {Sys}` runs `sys_run` itself, through a callee and through a callback
// `names only {Sys}` holds `Sys`, an op-less effect's one op, the capability itself (decision 5760), so the declared `sy: Sys`, `g`'s and the callback's `sys_run` are admitted in the checker and in `effect-row`; the ground is unconstrained, so the root `Sys`'s `{io, block}` is too.
//~ OUTCOME value 3
limit soft = names only {Sys};
fn g[sy: Sys]() -> Int { match sys_run[sy](op_cwd()) { Ok(d) => { let r = sys_run[sy](op_close(d)); 1 }, Err(e) => e } }
fn f[sy: Sys](cb: fn() -> Int) -> Int within soft { (match sys_run[sy](op_cwd()) { Ok(d) => { let r = sys_run[sy](op_close(d)); 1 }, Err(e) => e }) +% g[sy]() +% cb() }
fn main[sy: Sys]() -> Int { f[sy](|| -> Int { match sys_run[sy](op_cwd()) { Ok(d) => { let r = sys_run[sy](op_close(d)); 1 }, Err(e) => e } }) }
//| fn f(cb: fn() -> Int) -> Int within soft with Sys { (match sys_run(op_cwd()) { Ok(d) => { let r = sys_run(op_close(d)); 1 }, Err(e) => e }) +% g() +% cb() }
