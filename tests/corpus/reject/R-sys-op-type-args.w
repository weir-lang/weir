// corpus.md §5.K.26 R-sys-op-type-args ❌ W-Arity: a device op under `sys_run` takes neither type arguments nor capability arguments

//~ ERROR W-Arity @6
//~ ERROR W-Arity @7
fn main[sy: Sys]() -> Int {
    let a = match sys_run[sy](op_listen<Int>(8080, 4)) { Ok(l) => { sys_run[sy](op_close(l)); 0 }, Err(e) => e };
    let b = match sys_run[sy](op_listen[sy](8080, 4)) { Ok(l) => { sys_run[sy](op_close(l)); 0 }, Err(e) => e };
    a +% b
}
