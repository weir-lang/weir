// corpus.md §5.R.6 R-sys-realtime-scope ❌ R-Sys, R-Device, W-Arity: `op_realtime` is `sys_run`'s operand under the root's `Sys` only, as `op_now` is: `sys_try` does not take it (it never would block), another effect's capability does not run it, it does not stand alone as a value, and it takes no argument
//~ UNCHECKED ill-formed

//~ ERROR R-Sys @9
//~ ERROR R-Device @10
//~ ERROR W-Arity @12
//~ ERROR R-Sys @13
effect Other { tail op o() -> Int; }
fn g[o: Other]() -> Int { sys_run[o](op_realtime()) }
fn h() -> Int { op_realtime() }
fn main[sy: Sys]() -> Int {
    let late = sys_run[sy](op_realtime(5));
    match sys_try[sy](op_realtime()) { Some(t) => t, None => 0 }
}
