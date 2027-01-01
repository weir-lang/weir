// A listener bound to `0.0.0.0` takes a connection made to `127.0.0.1` on its port and echoes its
// byte back; with the listener closed, a connect to the port is refused (`ECONNREFUSED`, 111).
// `main` returns the echoed byte, 7, and a check that fails names itself in the trace. Every op
// is a blocking `sys_run`: a connect to a listener completes before its accept. The test replaces
// port 8084.
// The address record (systems.md §27.2) of port 8084 of `net.0.0.last`.
fn at(net: u8, last: u8) -> Array[8] u8 {
    let port = 8084u16;
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), net, 0u8, 0u8, last]
}
fn refused[sy: Sys](last: u8) -> Unit {
    let a = at(127u8, last);
    match sys_run[sy](op_connect(array_view(&a), 9223372036854775807)) {
        Ok(c) => { sys_run[sy](op_close(c)); event("connected with no listener") },
        Err(e) => if e == 111 { () } else { event("not refused") }
    }
}
fn echo[sy: Sys, p: Panic](l: &Fd) -> Int {
    let a = at(127u8, 1u8);
    match sys_run[sy](op_connect(array_view(&a), 9223372036854775807)) {
        Ok(c) => {
            let got = match sys_run[sy](op_accept(l, 9223372036854775807)) {
                Ok(s) => {
                    let out: Array[1] u8 = array_repeat(0u8, 1);
                    byte_set[p](array_view_mut(&mut out), 0, 7u8);
                    let inb: Array[1] u8 = array_repeat(0u8, 1);
                    let back: Array[1] u8 = array_repeat(0u8, 1);
                    let _ = sys_run[sy](op_send(&c, array_view(&out), 9223372036854775807));
                    let _ = sys_run[sy](op_recv(&s, array_view_mut(&mut inb), 9223372036854775807));
                    let _ = sys_run[sy](op_send(&s, array_view(&inb), 9223372036854775807));
                    let _ = sys_run[sy](op_recv(&c, array_view_mut(&mut back), 9223372036854775807));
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
    let a = at(0u8, 0u8);
    match sys_run[sy](op_listen(array_view(&a), 4, 0)) {
        Ok(l) => {
            let got = echo[sy, p](&l);
            sys_run[sy](op_close(l));
            refused[sy](1u8);
            refused[sy](2u8);
            got
        },
        Err(e) => { event("listen 0.0.0.0"); e }
    }
}
