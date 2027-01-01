// corpus.md §5.R.6 A-net-shutdown-sim ✅ `op_shutdown` on the simulated network (systems.md §27.7): a write shutdown lets the peer read what was queued, then end of file, while the shutter still reads and its own send is `EPIPE`. Bytes reaching an end that shut both directions down reset the connection, as Linux's TCP does: that end reads what it had queued, then `ECONNRESET` once, a zero-length receive included, then end of file, and the sender's next send is `EPIPE`.
// Once reset, the connection has no peer address and no shutdown (`ENOTCONN`). A listener's write shutdown answers 0, `EINVAL` for a `how` past 2 comes before `ENOTCONN`, `ENOTSOCK` on a directory, and `op_sockname` reads the addresses back. World: the simulated network. The address record's port is little-endian at 2 (9000 is 40, 35) and the IPv4 octets follow at 4; the client's own end took 32768, the lowest free port.
//~ OUTCOME value 0
//~ TRACE sent ab, peer at 127.0.0.1:9000, own port 32768, listener's peer: ENOTCONN, short record: ERANGE, a socket's mode 0140777, shut write, read ab, then end of file, reply read, send after shut: EPIPE, queued, shut read, an empty send resets nothing, later byte sent, empty read of a queue: 0, queued byte read first, then ECONNRESET to an empty read, then end of file, sender after the reset: EPIPE, peer after the reset: ENOTCONN, shutdown after the reset: ENOTCONN, how 3: EINVAL, listener write shutdown: 0, directory: ENOTSOCK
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
fn at(b: &Slice u8, i: usize) -> Int {
    match byte_get(b, i) { Some(v) => from<u8, Int>(v), None => 0 -% 1 }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let ab: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut ab), 0, "ab");
    let one: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut one), 0, "x");
    let seven: Array[7] u8 = array_repeat(0u8, 7);
    let meta: Array[128] u8 = array_repeat(0u8, 128);
    let buf: Array[4] u8 = array_repeat(0u8, 4);
    let none: Array[0] u8 = array_repeat(0u8, 0);
    let rec: Array[8] u8 = array_repeat(0u8, 8);
    match sys_run[sy](op_listen(b"\x04\x00\x28\x23\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            match sys_run[sy](op_connect(b"\x04\x00\x28\x23\x7f\x00\x00\x01", 9223372036854775807)) {
                Ok(c) => {
                    match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                        Ok(s) => {
                            check(count(sys_run[sy](op_send(&c, array_view(&ab), 9223372036854775807))) == 2, "sent ab");
                            let n = count(sys_run[sy](op_sockname(&c, 1, array_view_mut(&mut rec))));
                            check(both(both(n == 8, at(array_view(&rec), 0usize) == 4), both(both(at(array_view(&rec), 2usize) == 40, at(array_view(&rec), 3usize) == 35), both(at(array_view(&rec), 4usize) == 127, at(array_view(&rec), 7usize) == 1))), "peer at 127.0.0.1:9000");
                            let n = count(sys_run[sy](op_sockname(&c, 0, array_view_mut(&mut rec))));
                            check(both(n == 8, both(at(array_view(&rec), 2usize) == 0, at(array_view(&rec), 3usize) == 128)), "own port 32768");
                            check(count(sys_run[sy](op_sockname(&l, 1, array_view_mut(&mut rec)))) == 0 -% 107, "listener's peer: ENOTCONN");
                            check(count(sys_run[sy](op_sockname(&c, 0, array_view_mut(&mut seven)))) == 0 -% 34, "short record: ERANGE");
                            let r = count(sys_run[sy](op_fstat(&c, array_view_mut(&mut meta))));
                            check(both(r == 128, from<u32, Int>(load_le<u32>[p](array_view(&meta), 4usize)) == 49663), "a socket's mode 0140777");
                            check(unit(sys_run[sy](op_shutdown(&c, 1))) == 0, "shut write");
                            check(count(sys_run[sy](op_recv(&s, array_view_mut(&mut buf), 9223372036854775807))) == 2, "read ab");
                            check(count(sys_run[sy](op_recv(&s, array_view_mut(&mut buf), 9223372036854775807))) == 0, "then end of file");
                            let sent = count(sys_run[sy](op_send(&s, array_view(&one), 9223372036854775807)));
                            check(both(sent == 1, count(sys_run[sy](op_recv(&c, array_view_mut(&mut buf), 9223372036854775807))) == 1), "reply read");
                            check(count(sys_run[sy](op_send(&c, array_view(&one), 9223372036854775807))) == 0 -% 32, "send after shut: EPIPE");
                            check(count(sys_run[sy](op_send(&s, array_view(&one), 9223372036854775807))) == 1, "queued");
                            check(unit(sys_run[sy](op_shutdown(&c, 0))) == 0, "shut read");
                            let empty = count(sys_run[sy](op_send(&s, array_view(&none), 9223372036854775807)));
                            check(both(empty == 0, count(sys_run[sy](op_sockname(&c, 1, array_view_mut(&mut rec)))) == 8), "an empty send resets nothing");
                            check(count(sys_run[sy](op_send(&s, array_view(&one), 9223372036854775807))) == 1, "later byte sent");
                            check(count(sys_run[sy](op_recv(&c, array_view_mut(&mut none), 9223372036854775807))) == 0, "empty read of a queue: 0");
                            check(count(sys_run[sy](op_recv(&c, array_view_mut(&mut buf), 9223372036854775807))) == 1, "queued byte read first");
                            check(count(sys_run[sy](op_recv(&c, array_view_mut(&mut none), 9223372036854775807))) == 0 -% 104, "then ECONNRESET to an empty read");
                            check(count(sys_run[sy](op_recv(&c, array_view_mut(&mut buf), 9223372036854775807))) == 0, "then end of file");
                            check(count(sys_run[sy](op_send(&s, array_view(&one), 9223372036854775807))) == 0 -% 32, "sender after the reset: EPIPE");
                            check(count(sys_run[sy](op_sockname(&c, 1, array_view_mut(&mut rec)))) == 0 -% 107, "peer after the reset: ENOTCONN");
                            check(unit(sys_run[sy](op_shutdown(&s, 1))) == 107, "shutdown after the reset: ENOTCONN");
                            check(unit(sys_run[sy](op_shutdown(&c, 3))) == 22, "how 3: EINVAL");
                            check(unit(sys_run[sy](op_shutdown(&l, 1))) == 0, "listener write shutdown: 0");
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
            sys_run[sy](op_close(l));
            ()
        },
        Err(e) => event("wrong")
    };
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(unit(sys_run[sy](op_shutdown(&d, 2))) == 88, "directory: ENOTSOCK");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
