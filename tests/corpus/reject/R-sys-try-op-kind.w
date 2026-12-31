// corpus.md §5.R.6 R-sys-try-op-kind ❌ R-Sys: `sys_try` takes only `op_recv`, `op_send` and `op_accept`, the ops with a would-block answer; `op_timeout` and `op_close` have none, and the unchecked run refuses them
//~ UNCHECKED ill-formed

//~ ERROR R-Sys @8
//~ ERROR R-Sys @9
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_try[sy](op_timeout(5)) {
            Some(u) => match sys_try[sy](op_close(l)) { Some(v) => 1, None => 0 },
            None => { sys_run[sy](op_close(l)); 0 }
        },
        Err(e) => e
    }
}
