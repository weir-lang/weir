// A listener bound to `0.0.0.0` takes a connection made to `127.0.0.1` on its port and echoes its
// byte back; with the listener closed, a connect to the port is refused (`ECONNREFUSED`, 111).
// `main` returns the echoed byte, 7, and a check that fails names itself in the trace. Every op
// is a blocking `sys_run`: a connect to a listener completes before its accept. The test replaces
// port 8084.
fn refused[sy: Sys](ip: u32) -> Unit {
    match sys_run[sy](op_connect(ip, 8084u16)) {
        Ok(c) => { sys_run[sy](op_close(c)); event("connected with no listener") },
        Err(e) => if e == 111 { () } else { event("not refused") }
    }
}
fn echo[sy: Sys, p: Panic](l: &Fd) -> Int {
    match sys_run[sy](op_connect(0x7f000001u32, 8084u16)) {
        Ok(c) => {
            let got = match sys_run[sy](op_accept(l)) {
                Ok(s) => {
                    let out: Array[1] u8 = array_repeat(0u8, 1);
                    byte_set[p](array_view_mut(&mut out), 0, 7u8);
                    let inb: Array[1] u8 = array_repeat(0u8, 1);
                    let back: Array[1] u8 = array_repeat(0u8, 1);
                    let _ = sys_run[sy](op_send(&c, array_view(&out)));
                    let _ = sys_run[sy](op_recv(&s, array_view_mut(&mut inb)));
                    let _ = sys_run[sy](op_send(&s, array_view(&inb)));
                    let _ = sys_run[sy](op_recv(&c, array_view_mut(&mut back)));
                    sys_run[sy](op_close(s));
                    match byte_get(array_view(&back), 0) { Some(x) => from<u8, Int>(x), None => 0 }
                },
                Err(e) => { event("accept"); 0 }
            };
            sys_run[sy](op_close(c));
            got
        },
        Err(e) => { event("connect 127.0.0.1"); 0 }
    }
}
fn main[sy: Sys, p: Panic]() -> Int {
    match sys_run[sy](op_listen(0u32, 8084u16, 4)) {
        Ok(l) => {
            let got = echo[sy, p](&l);
            sys_run[sy](op_close(l));
            refused[sy](0x7f000001u32);
            refused[sy](0x7f000002u32);
            got
        },
        Err(e) => { event("listen 0.0.0.0"); e }
    }
}
