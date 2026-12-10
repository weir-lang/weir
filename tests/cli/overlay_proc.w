// A hash of the first 64 bytes of `io` beneath preopen `proc`, after a coin.
fn main[sy: Sys, p: Panic]() -> Int {
    let name: Bytes[4] = bytes_new(4);
    put_str[p](&mut name, 0, "proc");
    let io: Bytes[2] = bytes_new(2);
    put_str[p](&mut io, 0, "io");
    let buf: Bytes[64] = bytes_new(64);
    let side = if coin() { 1 } else { 2 };
    match sys_run[sy](op_preopen(&name)) {
        Ok(d) => {
            let h = match sys_run[sy](op_openat(&d, &io, 1)) {
                Ok(f) => {
                    sys_run[sy](op_read_at(&f, &mut buf, 0usize));
                    sys_run[sy](op_close(f));
                    let s = 0;
                    for i in 0usize..64usize {
                        match byte_get(&buf, i) { Some(v) => { s = s *% 31 +% wrap<u8, Int>(v) }, None => () }
                    };
                    s
                },
                Err(e) => 0 -% e
            };
            sys_run[sy](op_close(d));
            h
        },
        Err(e) => 0 -% e
    }
}
