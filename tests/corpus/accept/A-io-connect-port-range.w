// corpus.md §5.R.6 A-io-connect-port-range ✅ `op_connect` to port 0 fails with `EINVAL` (value 22) while a listener is open: port 0 names no socket (decision 560); a port past 65535 is no `u16`, so none is truncated to reach a listener
//~ OUTCOME value 22
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x87\x47\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            let r = match sys_run[sy](op_connect(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 9223372036854775807)) {
                Ok(c) => { sys_run[sy](op_close(c)); 0 },
                Err(e) => e
            };
            sys_run[sy](op_close(l));
            r
        },
        Err(e) => 1
    }
}
