// corpus.md §5.R.6 R-sys-now-scope ❌ R-Sys, R-Device, W-Arity: `op_now` is `sys_run`'s operand under the root's `Sys` only: `sys_try` does not take it (it never would block), another effect's capability does not run it, it does not stand alone as a value, and it takes no argument
//~ UNCHECKED ill-formed

//~ ERROR R-Sys @9
//~ ERROR R-Device @10
//~ ERROR W-Arity @12
//~ ERROR R-Sys @13
effect Other { tail op o() -> Int; }
fn g[o: Other]() -> Int { sys_run[o](op_now()) }
fn h() -> Int { op_now() }
fn main[sy: Sys]() -> Int {
    let late = sys_run[sy](op_now(5));
    match sys_try[sy](op_now()) { Some(t) => t, None => 0 }
}
