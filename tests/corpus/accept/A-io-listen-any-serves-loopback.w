// corpus.md §5.R.6 A-io-listen-any-serves-loopback ✅ A listener on `0.0.0.0:p` takes the connections to every address of the simulated host, `127.0.0.0/8`: a connect to `127.0.0.1:p`, to `127.0.0.2:p` and to `0.0.0.0:p` (the host itself, as on Linux) each queues on it, and it accepts all three
//~ OUTCOME value 3
// The simulated network is one host whose addresses are loopback's (syntax.md "Built-ins").
fn connect[sy: Sys](ip: u32) -> Int {
    match sys_run[sy](op_connect(ip, 8080u16)) {
        Ok(c) => { sys_run[sy](op_close(c)); 1 },
        Err(e) => e *% 1000
    }
}
fn accept[sy: Sys](l: &Fd) -> Int {
    match sys_run[sy](op_accept(l)) {
        Ok(s) => { sys_run[sy](op_close(s)); 1 },
        Err(e) => e *% 1000
    }
}
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(0u32, 8080u16, 4)) {
        Ok(l) => {
            let made = connect[sy](0x7f000001u32) +% connect[sy](0x7f000002u32) +% connect[sy](0u32);
            let got = accept[sy](&l) +% accept[sy](&l) +% accept[sy](&l);
            sys_run[sy](op_close(l));
            if made == got { got } else { 0 -% 1 }
        },
        Err(e) => e
    }
}
