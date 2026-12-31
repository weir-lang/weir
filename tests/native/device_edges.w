// Decision 560: device operands at the edges of their domain, and positional ops on a
// socket, through the completion executor (`slot_submit`), so the real backends run every op on
// their worker (a `sys_run` from `main` would not reach the ring). A check that fails names itself
// in the trace; `main` returns 0. The file `f` is made beneath the working directory (`op_cwd`):
// the simulated tree's root, or the directory the test runs the binary in. The test replaces port
// 18411.
effect Dev {
    once op cwd() -> Result<Fd, Int>;
    once op openat(d: &Fd, path: &Slice u8, flags: Int) -> Result<Fd, Int>;
    once op listen(at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(at: &Slice u8) -> Result<Fd, Int>;
    once op accept(l: &Fd) -> Result<Fd, Int>;
    once op write_at(c: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    once op read_at(c: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;
    once op poll(c: &Fd, mask: Int) -> Result<Int, Int>;
    once op shutdown(c: &Fd, how: Int) -> Result<Unit, Int>;
    once op sockname(c: &Fd, peer: Int, b: &mut Slice u8) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler Open[rx: Reactor](s: Slots[Unit, once]) for Dev shared strict cross {
    once cwd() cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_cwd()); () }
    once openat(d: &Fd, path: &Slice u8, flags: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_openat(d, path, flags, 0o644)); () }
    once listen(at: &Slice u8, backlog: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_listen(at, backlog, 0)); () }
    once connect(at: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_connect(at, 9223372036854775807)); () }
    once accept(l: &Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_accept(l, 9223372036854775807)); () }
    once write_at(c: &Fd, b: &Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_write_at(c, b, off)); () }
    once read_at(c: &Fd, b: &mut Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_read_at(c, b, off)); () }
    once poll(c: &Fd, mask: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_poll(c, mask, 9223372036854775807)); () }
    once shutdown(c: &Fd, how: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_shutdown(c, how)); () }
    once sockname(c: &Fd, peer: Int, b: &mut Slice u8) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_sockname(c, peer, b)); () }
    linear close(fd: Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_close(fd)); () }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[rx](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn port() -> u16 { 18411 }
// The address record (systems.md §27.2) of port `port` of `net.0.0.last`.
fn at(net: u8, last: u8, port: u16) -> Array[8] u8 {
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), net, 0u8, 0u8, last]
}
// The file's name, `f`.
fn name[p: Panic]() -> Array[1] u8 {
    let b: Array[1] u8 = array_repeat(0u8, 1);
    byte_set[p](array_view_mut(&mut b), 0, 102u8);
    b
}
// An access's errno, 0 for a success.
fn code(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => 0, Err(e) => e }
}
fn check_errno(what: Str, got: Int, want: Int) -> Unit {
    if got == want { () } else { event(what) }
}
// A record's port, little-endian at 2 (systems.md §27.2).
fn port_of[p: Panic](r: Result<usize, Int>, b: &Slice u8) -> Int {
    match r { Ok(n) => from<u16, Int>(load_le<u16>[p](b, 2usize)), Err(e) => 0 -% e }
}
fn main[rx: Reactor, al: Alloc, p: Panic]() -> Int {
    let ab: Array[2] u8 = array_repeat(0u8, 2);
    byte_set[p](array_view_mut(&mut ab), 0, 65u8);
    byte_set[p](array_view_mut(&mut ab), 1, 66u8);
    let z: Array[1] u8 = array_repeat(0u8, 1);
    byte_set[p](array_view_mut(&mut z), 0, 90u8);
    let back: Array[2] u8 = array_repeat(0u8, 2);
    let f_name = name[p]();
    with ex = Open[rx](slots[al]()) {
        match ex.cwd() {
            Ok(d) => {
                // READ | WRITE | CREATE | TRUNC
                let opened = ex.openat(&d, array_view(&f_name), 15) on_abort { ex.close(d); () };
                match opened {
                    Ok(f) => {
                        let w0 = ex.write_at(&f, array_view(&ab), 0usize) on_abort { ex.close(f); ex.close(d); () };
                        check_errno("write_at 0", code(w0), 0);
                        let w1 = ex.write_at(&f, array_view(&z), 18446744073709551615usize) on_abort { ex.close(f); ex.close(d); () };
                        check_errno("write_at usize::MAX", code(w1), 22);
                        let w2 = ex.write_at(&f, array_view(&z), 9223372036854775808usize) on_abort { ex.close(f); ex.close(d); () };
                        check_errno("write_at i64::MAX + 1", code(w2), 22);
                        let w3 = ex.write_at(&f, array_view(&z), 9223372036854775807usize) on_abort { ex.close(f); ex.close(d); () };
                        check_errno("write_at ending past i64::MAX", code(w3), 22);
                        let r1 = ex.read_at(&f, array_view_mut(&mut back), 18446744073709551615usize) on_abort { ex.close(f); ex.close(d); () };
                        check_errno("read_at usize::MAX", code(r1), 22);
                        let r2 = ex.read_at(&f, array_view_mut(&mut back), 0usize) on_abort { ex.close(f); ex.close(d); () };
                        check_errno("read_at 0", code(r2), 0);
                        // The out-of-range writes left the in-range one's bytes in place.
                        match byte_get(array_view(&back), 0usize) {
                            Some(b) => if b == 65u8 { () } else { event("byte 0") },
                            None => event("byte 0")
                        };
                        ex.close(f); ()
                    },
                    Err(e) => event("openat")
                };
                ex.close(d); ()
            },
            Err(e) => event("cwd")
        };
        let lo = at(127u8, 1u8, port());
        match ex.listen(array_view(&lo), 4) {
            Ok(l) => {
                let rc = ex.connect(array_view(&lo)) on_abort { ex.close(l); () };
                match rc {
                    Ok(c) => {
                        let ra = ex.accept(&l) on_abort { ex.close(c); ex.close(l); () };
                        match ra {
                            Ok(s) => {
                                let s1 = ex.write_at(&c, array_view(&ab), 0usize) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("write_at socket", code(s1), 29);
                                let s2 = ex.read_at(&c, array_view_mut(&mut back), 0usize) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("read_at socket", code(s2), 29);
                                let s3 = ex.write_at(&c, array_view(&ab), 18446744073709551615usize) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("write_at socket usize::MAX", code(s3), 22);
                                let p1 = ex.poll(&c, 4) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("poll POLLOUT", match p1 { Ok(m) => 0, Err(e) => e }, 0);
                                let p2 = ex.poll(&c, 0) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("poll 0", match p2 { Ok(m) => 0, Err(e) => e }, 22);
                                // EPOLLONESHOT, EPOLLET and EPOLLEXCLUSIVE beside POLLOUT.
                                let p3 = ex.poll(&c, 1073741828) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("poll EPOLLONESHOT", match p3 { Ok(m) => 0, Err(e) => e }, 22);
                                let p4 = ex.poll(&c, 2147483652) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("poll EPOLLET", match p4 { Ok(m) => 0, Err(e) => e }, 22);
                                let p5 = ex.poll(&c, 268435460) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("poll EPOLLEXCLUSIVE", match p5 { Ok(m) => 0, Err(e) => e }, 22);
                                // The socket ops' operand domain (systems.md §27.2), and the
                                // addresses both ends and the listener read back.
                                let rec: Array[8] u8 = array_repeat(0u8, 8);
                                let short: Array[7] u8 = array_repeat(0u8, 7);
                                let h3 = ex.shutdown(&c, 3) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("shutdown how 3", match h3 { Ok(u) => 0, Err(e) => e }, 22);
                                let n2 = ex.sockname(&c, 2, array_view_mut(&mut rec)) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("sockname peer 2", code(n2), 22);
                                let n3 = ex.sockname(&c, 1, array_view_mut(&mut short)) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("sockname short", code(n3), 34);
                                let n4 = ex.sockname(&l, 1, array_view_mut(&mut rec)) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("listener's peer", code(n4), 107);
                                let n5 = ex.sockname(&c, 1, array_view_mut(&mut rec)) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("client's peer port", port_of[p](n5, array_view(&rec)), from<u16, Int>(port()));
                                let n6 = ex.sockname(&s, 0, array_view_mut(&mut rec)) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("server's own port", port_of[p](n6, array_view(&rec)), from<u16, Int>(port()));
                                let n7 = ex.sockname(&l, 0, array_view_mut(&mut rec)) on_abort { ex.close(s); ex.close(c); ex.close(l); () };
                                check_errno("listener's port", port_of[p](n7, array_view(&rec)), from<u16, Int>(port()));
                                ex.close(s); ()
                            },
                            Err(e) => event("accept")
                        };
                        ex.close(c); ()
                    },
                    Err(e) => event("connect")
                };
                // `0.0.0.0` holds every address of the host, this listener's too; `127.0.0.2` is
                // an address of the host no listener has.
                let any = at(0u8, 0u8, port());
                let all = ex.listen(array_view(&any), 4) on_abort { ex.close(l); () };
                match all {
                    Ok(x) => { ex.close(x); event("listen 0.0.0.0 beside a listener") },
                    Err(e) => check_errno("listen 0.0.0.0 beside a listener", e, 98)
                };
                let two = at(127u8, 2u8, port());
                let far = ex.connect(array_view(&two)) on_abort { ex.close(l); () };
                match far {
                    Ok(x) => { ex.close(x); event("connect 127.0.0.2") },
                    Err(e) => check_errno("connect 127.0.0.2", e, 111)
                };
                ex.close(l); ()
            },
            Err(e) => event("listen")
        };
        match ex.listen(array_view(&lo), 0) {
            Ok(x) => { ex.close(x); event("listen backlog 0") },
            Err(e) => check_errno("listen backlog 0", e, 22)
        };
        // Port 0 binds a port the device picks (systems.md §27.7), on every device.
        match ex.listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4) {
            Ok(x) => { ex.close(x); () },
            Err(e) => event("listen port 0 refused")
        };
        match ex.connect(b"\x04\x00\x00\x00\x7f\x00\x00\x01") {
            Ok(x) => { ex.close(x); event("connect port 0") },
            Err(e) => check_errno("connect port 0", e, 22)
        }
    };
    0
}
