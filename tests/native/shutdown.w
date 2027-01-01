// Systems.md §27.7 as Linux's TCP answers it (`shutdown_real_backends`), on the simulator and on
// each real backend alike: a listener on port 0 reads its picked port back; a listen on a
// connection's own port is `EADDRINUSE`; after a read shutdown an empty inbox reads end of file
// at once and a byte the peer sends later is still read (the probe §27.7 left [INFERENCE]); data
// reaching an end shut both ways resets the connection, the receiver reading `ECONNRESET`, the
// sender's next send `EPIPE`, its peer's name and its shutdown `ENOTCONN`; a listener's write
// shutdown is a no-op and its read shutdown stops it (a connect refused, an accept `EINVAL`).
// Each check names itself in the trace, a failed one as `wrong`.
fn count(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn unit(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
fn check(ok: Bool, what: Str) -> Unit {
    if ok { event(what) } else { event("wrong") }
}
// A record's port, little-endian at 2 (systems.md §27.2), or `0 - errno`.
fn port_of[p: Panic](r: Result<usize, Int>, b: &Slice u8) -> Int {
    match r { Ok(n) => from<u16, Int>(load_le<u16>[p](b, 2usize)), Err(e) => 0 -% e }
}
// Receives until a byte or an error comes, waiting 1 ms after each end of file, 2000 times at
// most: a real kernel delivers a byte or a reset a moment after its sender's call returns.
fn recv_some[sy: Sys](c: &Fd, b: &mut Slice u8) -> Int {
    let n = 0;
    let tries = 0;
    loop {
        n = count(sys_run[sy](op_recv(c, b, 9223372036854775807)));
        if n == 0 { () } else { break };
        if tries == 2000 { break } else { () };
        tries = tries +% 1;
        sys_run[sy](op_timeout(1000000));
        ()
    };
    n
}
// Sends until a send fails, waiting 1 ms after each success, 2000 times at most; the errno.
fn send_fails[sy: Sys](c: &Fd, b: &Slice u8) -> Int {
    let n = 0;
    let tries = 0;
    loop {
        n = count(sys_run[sy](op_send(c, b, 9223372036854775807)));
        if n < 0 { break } else { () };
        if tries == 2000 { break } else { () };
        tries = tries +% 1;
        sys_run[sy](op_timeout(1000000));
        ()
    };
    0 -% n
}
fn main[sy: Sys, p: Panic]() -> Int {
    let rec: Array[8] u8 = array_repeat(0u8, 8);
    let one: Array[1] u8 = array_repeat(0u8, 1);
    byte_set[p](array_view_mut(&mut one), 0, 120u8);
    let got: Array[4] u8 = array_repeat(0u8, 4);
    match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 8, 0)) {
        Ok(l) => {
            let lp = port_of[p](sys_run[sy](op_sockname(&l, 0, array_view_mut(&mut rec))), array_view(&rec));
            check(lp > 0, "port picked");
            // Its record is the address a connect takes.
            let there = rec;
            match sys_run[sy](op_connect(array_view(&there), 9223372036854775807)) {
                Ok(c) => {
                    match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                        Ok(s) => {
                            let cp = port_of[p](sys_run[sy](op_sockname(&c, 0, array_view_mut(&mut rec))), array_view(&rec));
                            check(port_of[p](sys_run[sy](op_sockname(&s, 1, array_view_mut(&mut rec))), array_view(&rec)) == cp, "server's peer: the client");
                            match sys_run[sy](op_listen(array_view(&rec), 4, 0)) {
                                Ok(x) => { sys_run[sy](op_close(x)); event("wrong") },
                                Err(e) => check(e == 98, "client's port: EADDRINUSE")
                            };
                            check(unit(sys_run[sy](op_shutdown(&c, 0))) == 0, "c shut read");
                            check(count(sys_run[sy](op_recv(&c, array_view_mut(&mut got), 9223372036854775807))) == 0, "c: end of file");
                            check(count(sys_run[sy](op_send(&s, array_view(&one), 9223372036854775807))) == 1, "s sends");
                            check(recv_some[sy](&c, array_view_mut(&mut got)) == 1, "c reads the later byte");
                            check(unit(sys_run[sy](op_shutdown(&c, 1))) == 0, "c shut write");
                            check(count(sys_run[sy](op_recv(&s, array_view_mut(&mut got), 9223372036854775807))) == 0, "s: end of file");
                            check(count(sys_run[sy](op_send(&s, array_view(&one), 9223372036854775807))) == 1, "s sends to an end shut both ways");
                            check(recv_some[sy](&c, array_view_mut(&mut got)) == 0 -% 104, "c: ECONNRESET");
                            check(send_fails[sy](&s, array_view(&one)) == 32, "s: EPIPE");
                            check(count(sys_run[sy](op_sockname(&s, 1, array_view_mut(&mut rec)))) == 0 -% 107, "s's peer: ENOTCONN");
                            check(unit(sys_run[sy](op_shutdown(&s, 1))) == 107, "s shut: ENOTCONN");
                            sys_run[sy](op_close(s));
                            ()
                        },
                        Err(e) => event("wrong")
                    };
                    sys_run[sy](op_close(c));
                    ()
                },
                Err(e) => event("wrong")
            };
            check(unit(sys_run[sy](op_shutdown(&l, 1))) == 0, "listener shut write: 0");
            check(unit(sys_run[sy](op_shutdown(&l, 0))) == 0, "listener shut read: 0");
            match sys_run[sy](op_connect(array_view(&there), 9223372036854775807)) {
                Ok(x) => { sys_run[sy](op_close(x)); event("wrong") },
                Err(e) => check(e == 111, "stopped: ECONNREFUSED")
            };
            match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(x) => { sys_run[sy](op_close(x)); event("wrong") },
                Err(e) => check(e == 22, "stopped: accept EINVAL")
            };
            sys_run[sy](op_close(l));
            0
        },
        Err(e) => e
    }
}
