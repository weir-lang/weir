// corpus.md §5.R.6 A-net-shutdown-read-sim ✅ The simulated network answers as Linux's TCP does (systems.md §27.7): a read shutdown answers end of file past the inbox but keeps the bytes that arrive later. A connection whose two directions both ended, by shutdowns or a close, has no peer address and no shutdown (`ENOTCONN`). An explicit listen on a connect's own port is `EADDRINUSE`, while an accepted end leaves its port free.
// A listener's write shutdown changes nothing, a read shutdown stops it: a connect is refused, an accept `EINVAL`, its address free to a new listener, a second shutdown `ENOTCONN`, and the connection it had not accepted closed (the peer reads end of file, where Linux resets it). World: the simulated network; the first connect's own end takes 32768.
//~ OUTCOME value 0
//~ TRACE shut read, end of file, later byte kept, then end of file, listen on the connect's port: EADDRINUSE, listen beside an accepted end, shut write too, peer after both ends: ENOTCONN, shutdown after both ends: ENOTCONN, own address kept, peer after a shutdown each: ENOTCONN, stopped listener: write shutdown 0, read shutdown 0, connect: ECONNREFUSED, accept: EINVAL, second shutdown: ENOTCONN, pending connection closed, listen on its port
fn count(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn unit(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
fn check(ok: Bool, what: Str) -> Unit {
    if ok { event(what) } else { event("wrong") }
}
fn both(a: Bool, b: Bool) -> Bool {
    if a { b } else { false }
}
fn listen_code[sy: Sys](at: &Slice u8) -> Int {
    match sys_run[sy](op_listen(at, 4, 0)) {
        Ok(l) => { sys_run[sy](op_close(l)); 0 },
        Err(e) => e
    }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let one: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut one), 0, "x");
    let buf: Array[4] u8 = array_repeat(0u8, 4);
    let rec: Array[8] u8 = array_repeat(0u8, 8);
    match sys_run[sy](op_listen(b"\x04\x00\x28\x23\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            match sys_run[sy](op_connect(b"\x04\x00\x28\x23\x7f\x00\x00\x01", 9223372036854775807)) {
                Ok(c) => {
                    match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                        Ok(s) => {
                            check(unit(sys_run[sy](op_shutdown(&c, 0))) == 0, "shut read");
                            check(count(sys_run[sy](op_recv(&c, array_view_mut(&mut buf), 9223372036854775807))) == 0, "end of file");
                            let sent = count(sys_run[sy](op_send(&s, array_view(&one), 9223372036854775807)));
                            check(both(sent == 1, count(sys_run[sy](op_recv(&c, array_view_mut(&mut buf), 9223372036854775807))) == 1), "later byte kept");
                            check(count(sys_run[sy](op_recv(&c, array_view_mut(&mut buf), 9223372036854775807))) == 0, "then end of file");
                            check(listen_code[sy](b"\x04\x00\x00\x80\x7f\x00\x00\x01") == 98, "listen on the connect's port: EADDRINUSE");
                            sys_run[sy](op_close(l));
                            check(listen_code[sy](b"\x04\x00\x28\x23\x7f\x00\x00\x01") == 0, "listen beside an accepted end");
                            check(unit(sys_run[sy](op_shutdown(&c, 1))) == 0, "shut write too");
                            sys_run[sy](op_close(s));
                            check(count(sys_run[sy](op_sockname(&c, 1, array_view_mut(&mut rec)))) == 0 -% 107, "peer after both ends: ENOTCONN");
                            check(unit(sys_run[sy](op_shutdown(&c, 0))) == 107, "shutdown after both ends: ENOTCONN");
                            check(count(sys_run[sy](op_sockname(&c, 0, array_view_mut(&mut rec)))) == 8, "own address kept");
                            ()
                        },
                        Err(e) => { sys_run[sy](op_close(l)); event("wrong") }
                    };
                    sys_run[sy](op_close(c));
                    ()
                },
                Err(e) => { sys_run[sy](op_close(l)); event("wrong") }
            };
            ()
        },
        Err(e) => event("wrong")
    };
    match sys_run[sy](op_listen(b"\x04\x00\x29\x23\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            match sys_run[sy](op_connect(b"\x04\x00\x29\x23\x7f\x00\x00\x01", 9223372036854775807)) {
                Ok(c) => {
                    match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                        Ok(s) => {
                            let a = unit(sys_run[sy](op_shutdown(&c, 1)));
                            let b = unit(sys_run[sy](op_shutdown(&s, 1)));
                            let pc = count(sys_run[sy](op_sockname(&c, 1, array_view_mut(&mut rec))));
                            let ps = count(sys_run[sy](op_sockname(&s, 1, array_view_mut(&mut rec))));
                            check(both(a +% b == 0, both(pc == 0 -% 107, ps == 0 -% 107)), "peer after a shutdown each: ENOTCONN");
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
            match sys_run[sy](op_connect(b"\x04\x00\x29\x23\x7f\x00\x00\x01", 9223372036854775807)) {
                Ok(c) => {
                    check(unit(sys_run[sy](op_shutdown(&l, 1))) == 0, "stopped listener: write shutdown 0");
                    check(unit(sys_run[sy](op_shutdown(&l, 0))) == 0, "read shutdown 0");
                    match sys_run[sy](op_connect(b"\x04\x00\x29\x23\x7f\x00\x00\x01", 9223372036854775807)) {
                        Ok(d) => { sys_run[sy](op_close(d)); event("wrong") },
                        Err(e) => check(e == 111, "connect: ECONNREFUSED")
                    };
                    match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                        Ok(s) => { sys_run[sy](op_close(s)); event("wrong") },
                        Err(e) => check(e == 22, "accept: EINVAL")
                    };
                    check(unit(sys_run[sy](op_shutdown(&l, 2))) == 107, "second shutdown: ENOTCONN");
                    check(count(sys_run[sy](op_recv(&c, array_view_mut(&mut buf), 9223372036854775807))) == 0, "pending connection closed");
                    check(listen_code[sy](b"\x04\x00\x29\x23\x7f\x00\x00\x01") == 0, "listen on its port");
                    sys_run[sy](op_close(c));
                    ()
                },
                Err(e) => event("wrong")
            };
            sys_run[sy](op_close(l));
            0
        },
        Err(e) => e
    }
}
