// `accept` on a listener nobody connects to is never enabled: the only strand blocks in
// `sys_run`, nothing else can run, and every interpreter interleaving (and the native run) ends
// `inconclusive deadlock`.
// Replaces tests/native.rs `accept_without_connector_deadlocks`.
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(0x7f000001u32, 9090u16, 4)) {
        Ok(l) => match sys_run[sy](op_accept(&l)) {
            Ok(s) => { sys_run[sy](op_close(s)); sys_run[sy](op_close(l)); 1 },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}

//> outcome: inconclusive (deadlock)
//> trace:
