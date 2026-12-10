// corpus.md §5.R.6 R-io-listen-port-int ❌ W-Type: `op_listen`'s port is a `u16` and its address a `u32` (R-Device clause 9), so an `Int` port, which could name none, is no operand; unchecked, the device refuses the operands as ill-formed
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main[sy: Sys]() -> Int {
    let port = 83847;
    match sys_run[sy](op_listen(0x7f000001u32, port, 4)) {
        Ok(l) => { sys_run[sy](op_close(l)); 0 },
        Err(e) => e
    }
}
