// corpus.md §5.R.6 A-io-listen-address-in-use ✅ `op_listen` fails with `EADDRINUSE` (98) when an open listener has the address: the same port on the same IP, or on `0.0.0.0` beside any IP either way round; two IPs share a port, and a closed listener frees its address
//~ OUTCOME value 98980198
fn code[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r {
        Ok(fd) => { sys_run[sy](op_close(fd)); 1 },
        Err(e) => e
    }
}
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            let same = code[sy](sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)));
            let any = code[sy](sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x00\x00\x00\x00", 4, 0)));
            let other = code[sy](sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x02", 4, 0)));
            sys_run[sy](op_close(l));
            let under = match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x00\x00\x00\x00", 4, 0)) {
                Ok(a) => {
                    let r = code[sy](sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)));
                    sys_run[sy](op_close(a));
                    r
                },
                Err(e) => 0
            };
            same *% 1000000 +% any *% 10000 +% other *% 100 +% under
        },
        Err(e) => e
    }
}
