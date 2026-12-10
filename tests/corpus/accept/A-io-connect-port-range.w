// corpus.md §5.R.6 A-io-connect-port-range ✅ `op_connect` to port 0 fails with `EINVAL` (value 22) while a listener is open: port 0 names no socket (decision 560); a port past 65535 is no `u16`, so none is truncated to reach a listener
//~ OUTCOME value 22
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(0x7f000001u32, 18311u16, 4)) {
        Ok(l) => {
            let r = match sys_run[sy](op_connect(0x7f000001u32, 0u16)) {
                Ok(c) => { sys_run[sy](op_close(c)); 0 },
                Err(e) => e
            };
            sys_run[sy](op_close(l));
            r
        },
        Err(e) => 1
    }
}
