// corpus.md §5.R.6 A-net-port-zero-sim ✅ `op_listen` on port 0 binds the lowest port from 32768 no listener or connection holds on the simulated network, deterministically, and `op_sockname` reads it back (systems.md §27.7): the first listener takes 32768, the second 32769, a connect to the second takes 32770 for its own end, and a third listener skips it. A `backlog` of 0 is still `EINVAL`, and a connect to `0.0.0.0` reaches the listener at `127.0.0.1`
// World: the simulated network. The address record's port is at 2, little-endian, its first octet at 4.
//~ OUTCOME value 0
//~ TRACE first 32768, second 32769, client end 32770, server end 32769 facing 32770, third 32771 past the client's, backlog 0: EINVAL, 0.0.0.0 reached at 127.0.0.1
fn check(ok: Bool, what: Str) -> Unit {
    if ok { event(what) } else { event("wrong") }
}
fn both(a: Bool, b: Bool) -> Bool {
    if a { b } else { false }
}
fn port[p: Panic, sy: Sys](f: &Fd, peer: Int) -> Int {
    let rec: Array[8] u8 = array_repeat(0u8, 8);
    match sys_run[sy](op_sockname(f, peer, array_view_mut(&mut rec))) {
        Ok(n) => from<u16, Int>(load_le<u16>[p](array_view(&rec), 2usize)),
        Err(e) => 0 -% e
    }
}
fn first_octet[sy: Sys](f: &Fd, peer: Int) -> Int {
    let rec: Array[8] u8 = array_repeat(0u8, 8);
    match sys_run[sy](op_sockname(f, peer, array_view_mut(&mut rec))) {
        Ok(n) => match byte_get(array_view(&rec), 4usize) { Some(b) => from<u8, Int>(b), None => 0 },
        Err(e) => 0 -% e
    }
}
fn main[sy: Sys, p: Panic]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4, 0)) {
        Ok(l1) => {
            check(port[p, sy](&l1, 0) == 32768, "first 32768");
            match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4, 0)) {
                Ok(l2) => {
                    check(port[p, sy](&l2, 0) == 32769, "second 32769");
                    match sys_run[sy](op_connect(b"\x04\x00\x01\x80\x7f\x00\x00\x01", 9223372036854775807)) {
                        Ok(c) => {
                            check(port[p, sy](&c, 0) == 32770, "client end 32770");
                            match sys_run[sy](op_accept(&l2, 9223372036854775807)) {
                                Ok(s) => {
                                    check(both(port[p, sy](&s, 0) == 32769, port[p, sy](&s, 1) == 32770), "server end 32769 facing 32770");
                                    let t = match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4, 0)) {
                                        Ok(l3) => { let q = port[p, sy](&l3, 0); sys_run[sy](op_close(l3)); q },
                                        Err(e) => 0 -% e
                                    };
                                    check(t == 32771, "third 32771 past the client's");
                                    let z = match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 0, 0)) {
                                        Ok(l4) => { sys_run[sy](op_close(l4)); 0 },
                                        Err(e) => e
                                    };
                                    check(z == 22, "backlog 0: EINVAL");
                                    let a = match sys_run[sy](op_connect(b"\x04\x00\x01\x80\x00\x00\x00\x00", 9223372036854775807)) {
                                        Ok(c2) => { let ip = first_octet[sy](&c2, 1); sys_run[sy](op_close(c2)); ip },
                                        Err(e) => 0 -% e
                                    };
                                    check(a == 127, "0.0.0.0 reached at 127.0.0.1");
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
                    sys_run[sy](op_close(l2));
                    ()
                },
                Err(e) => event("wrong")
            };
            sys_run[sy](op_close(l1));
            0
        },
        Err(e) => e
    }
}
