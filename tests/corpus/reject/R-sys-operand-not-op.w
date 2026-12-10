// corpus.md §5.R.6 R-sys-operand-not-op ❌ R-Sys: `sys_run`'s only operand is a device op, not an ordinary call

//~ ERROR R-Sys @5
fn f() -> Int { 1 }
fn g[s: Sys]() -> Int { sys_run[s](f()); 1 }
fn main[sy: Sys]() -> Int { g[sy]() }
