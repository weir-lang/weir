// corpus.md §5.R.6 A-io-connect-no-listener-at-address ✅ A connect to an address no listener serves is refused (`ECONNREFUSED`, 111), as to a port with none: `127.0.0.2:p` beside a listener on `127.0.0.1:p`, and `10.0.0.1:p`, no address of the simulated host, beside one on `0.0.0.0:p`; a listener bound to `10.0.0.1:q` is reached at exactly that address
//~ OUTCOME value 111111001
// The simulated network has no other host: an address outside `127.0.0.0/8` is reached only through a listener bound to it (syntax.md "Built-ins").
fn connect[sy: Sys](at: &Slice u8) -> Int {
    match sys_run[sy](op_connect(at, 9223372036854775807)) {
        Ok(c) => { sys_run[sy](op_close(c)); 1 },
        Err(e) => e
    }
}
fn listen[sy: Sys](at: &Slice u8) -> Result<Fd, Int> { sys_run[sy](op_listen(at, 4, 0)) }
fn main[sy: Sys]() -> Int {
    match listen[sy](b"\x04\x00\x90\x1f\x7f\x00\x00\x01") {
        Ok(lo) => match listen[sy](b"\x04\x00\x91\x1f\x00\x00\x00\x00") {
            Ok(any) => match listen[sy](b"\x04\x00\x92\x1f\x0a\x00\x00\x01") {
                Ok(far) => {
                    let a = connect[sy](b"\x04\x00\x90\x1f\x7f\x00\x00\x02");
                    let b = connect[sy](b"\x04\x00\x91\x1f\x0a\x00\x00\x01");
                    let c = connect[sy](b"\x04\x00\x92\x1f\x0a\x00\x00\x01");
                    sys_run[sy](op_close(far));
                    sys_run[sy](op_close(any));
                    sys_run[sy](op_close(lo));
                    a *% 1000000 +% b *% 1000 +% c
                },
                Err(e) => { sys_run[sy](op_close(any)); sys_run[sy](op_close(lo)); e }
            },
            Err(e) => { sys_run[sy](op_close(lo)); e }
        },
        Err(e) => e
    }
}
