// `accept` on a listener nobody connects to is never enabled: the only strand blocks in
// `sys_run`, nothing else can run, and every interpreter interleaving (and the native run) ends
// `inconclusive deadlock`.
// Replaces tests/native.rs `accept_without_connector_deadlocks`.
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x82\x23\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
            Ok(s) => { sys_run[sy](op_close(s)); sys_run[sy](op_close(l)); 1 },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}

//> outcome: inconclusive (deadlock)
//> trace:
