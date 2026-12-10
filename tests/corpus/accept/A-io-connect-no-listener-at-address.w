// corpus.md §5.R.6 A-io-connect-no-listener-at-address ✅ A connect to an address no listener serves is refused (`ECONNREFUSED`, 111), as to a port with none: `127.0.0.2:p` beside a listener on `127.0.0.1:p`, and `10.0.0.1:p`, no address of the simulated host, beside one on `0.0.0.0:p`; a listener bound to `10.0.0.1:q` is reached at exactly that address
//~ OUTCOME value 111111001
// The simulated network has no other host: an address outside `127.0.0.0/8` is reached only through a listener bound to it (syntax.md "Built-ins").
fn connect[sy: Sys](ip: u32, port: u16) -> Int {
    match sys_run[sy](op_connect(ip, port)) {
        Ok(c) => { sys_run[sy](op_close(c)); 1 },
        Err(e) => e
    }
}
fn listen[sy: Sys](ip: u32, port: u16) -> Result<Fd, Int> { sys_run[sy](op_listen(ip, port, 4)) }
fn main[sy: Sys]() -> Int {
    match listen[sy](0x7f000001u32, 8080u16) {
        Ok(lo) => match listen[sy](0u32, 8081u16) {
            Ok(any) => match listen[sy](0x0a000001u32, 8082u16) {
                Ok(far) => {
                    let a = connect[sy](0x7f000002u32, 8080u16);
                    let b = connect[sy](0x0a000001u32, 8081u16);
                    let c = connect[sy](0x0a000001u32, 8082u16);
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
