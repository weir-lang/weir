// A hash of the first 64 bytes of `io` beneath preopen `proc`, after a coin.
fn main[sy: Sys, p: Panic]() -> Int {
    let name: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut name), 0, "proc");
    let io: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut io), 0, "io");
    let buf: Array[64] u8 = array_repeat(0u8, 64);
    let side = if coin() { 1 } else { 2 };
    match sys_run[sy](op_preopen(array_view(&name))) {
        Ok(d) => {
            let h = match sys_run[sy](op_openat(&d, array_view(&io), 1, 0o644)) {
                Ok(f) => {
                    sys_run[sy](op_read_at(&f, array_view_mut(&mut buf), 0usize));
                    sys_run[sy](op_close(f));
                    let s = 0;
                    for i in 0usize..64usize {
                        match byte_get(array_view(&buf), i) { Some(v) => { s = s *% 31 +% wrap<u8, Int>(v) }, None => () }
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
