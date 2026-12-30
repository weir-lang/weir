// corpus.md §5.R.8 A-device-unbuilt-ops ✅ An op no device does yet answers `ENOSYS` (38), and so does a form of one that is built: a wait with a deadline, an IPv6 address record, a listen that shares its port, a new way to open, make, or rename a file. An operand outside its domain is `EINVAL` (22) all the same: an address record of no family or cut short, unknown flags, a mode past `0o777`
// World: the simulated network and tree.
//~ OUTCOME value 0
fn made[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
}
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => 0, Err(e) => e } }
fn done(r: Result<Unit, Int>) -> Int { match r { Ok(u) => 0, Err(e) => e } }
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn main[sy: Sys]() -> Int {
    let none = 9223372036854775807;
    let six = b"\x06\x00\x90\x1f\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00";
    let four = b"\x04\x00\x90\x1f\x7f\x00\x00\x01";
    let b: Array[24] u8 = array_repeat(0u8, 24);
    let c: Array[24] u8 = array_repeat(0u8, 24);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(done(sys_run[sy](op_linkat(&d, b"f", b"g"))), 38, "linkat");
            check(done(sys_run[sy](op_set_size(&d, 1, 0))), 38, "set_size");
            check(done(sys_run[sy](op_lock(&d, 1))), 38, "lock");
            check(made[sy](sys_run[sy](op_openat(&d, b"f", 134, 0o644))), 38, "openat append");
            check(made[sy](sys_run[sy](op_openat(&d, b"f", 257, 0o644))), 38, "openat nofollow");
            check(made[sy](sys_run[sy](op_openat(&d, b"f", 6, 0o600))), 38, "openat mode");
            check(made[sy](sys_run[sy](op_openat(&d, b"f", 6, 0o1000))), 22, "openat mode domain");
            check(done(sys_run[sy](op_mkdirat(&d, b"d", 0o700))), 38, "mkdirat mode");
            check(done(sys_run[sy](op_mkdirat(&d, b"d", 0o1000))), 22, "mkdirat mode domain");
            check(done(sys_run[sy](op_renameat(&d, b"f", b"g", 1))), 38, "renameat how");
            check(done(sys_run[sy](op_renameat(&d, b"f", b"g", 3))), 22, "renameat how domain");
            check(made[sy](sys_run[sy](op_bind(four, 0))), 38, "bind");
            check(count(sys_run[sy](op_send_to(&d, b"x", four, none))), 38, "send_to");
            check(count(sys_run[sy](op_recv_from(&d, array_view_mut(&mut b), array_view_mut(&mut c), none))), 38, "recv_from");
            check(done(sys_run[sy](op_set_option(&d, 1, 1))), 38, "set_option");
            check(match sys_run[sy](op_get_option(&d, 1)) { Ok(v) => 0, Err(e) => e }, 38, "get_option");
            check(count(sys_run[sy](op_resolve(b"localhost", array_view_mut(&mut b)))), 38, "resolve");
            check(made[sy](sys_run[sy](op_listen(six, 4, 0))), 38, "listen six");
            check(made[sy](sys_run[sy](op_listen(four, 4, 1))), 38, "listen shared");
            check(made[sy](sys_run[sy](op_listen(four, 4, 2))), 22, "listen flags");
            check(made[sy](sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00", 4, 0))), 22, "listen cut");
            check(made[sy](sys_run[sy](op_listen(b"\x05\x00\x90\x1f\x7f\x00\x00\x01", 4, 0))), 22, "listen family");
            check(made[sy](sys_run[sy](op_connect(four, 5))), 38, "connect deadline");
            check(match sys_run[sy](op_poll(&d, 1, 5)) { Ok(v) => 0, Err(e) => e }, 38, "poll deadline");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
