// corpus.md §5.R.8 A-io-options ✅ `op_set_option` and `op_get_option` name a socket's options by numbers of their own: no delay (1), keep-alive (2, idle seconds, 0 off), the receive and send buffers (3, 4, bytes) and broadcast (5). What is set is what is read, an accepted connection has its listener's, another option or a value none takes is `EINVAL` (22), broadcast, which a stream has not, `EOPNOTSUPP` (95), and a directory `ENOTSOCK` (88)
// Alike on every device.
//~ OUTCOME value 0
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn set[sy: Sys](s: &Fd, opt: Int, v: Int) -> Int { match sys_run[sy](op_set_option(s, opt, v)) { Ok(u) => 0, Err(e) => e } }
fn get[sy: Sys](s: &Fd, opt: Int) -> Int { match sys_run[sy](op_get_option(s, opt)) { Ok(v) => v, Err(e) => 0 -% e } }
fn try_all[sy: Sys](s: &Fd) -> Unit {
    check(get[sy](s, 1), 0, "no delay, as made");
    check(set[sy](s, 1, 1), 0, "no delay");
    check(get[sy](s, 1), 1, "no delay, set");
    check(get[sy](s, 2), 0, "keep-alive, as made");
    check(set[sy](s, 2, 40), 0, "keep-alive");
    check(get[sy](s, 2), 40, "keep-alive, set");
    check(set[sy](s, 2, 0), 0, "keep-alive off");
    check(get[sy](s, 2), 0, "keep-alive, off");
    check(set[sy](s, 2, 7), 0, "keep-alive again");
    check(set[sy](s, 3, 20000), 0, "receive buffer");
    check(get[sy](s, 3), 20000, "receive buffer, set");
    check(set[sy](s, 4, 30000), 0, "send buffer");
    check(get[sy](s, 4), 30000, "send buffer, set");
    check(set[sy](s, 5, 1), 95, "broadcast");
    check(get[sy](s, 5), 0 -% 95, "broadcast, read");
    check(set[sy](s, 0, 1), 22, "option 0");
    check(set[sy](s, 6, 1), 22, "option 6");
    check(get[sy](s, 0), 0 -% 22, "option 0, read");
    check(get[sy](s, 6), 0 -% 22, "option 6, read");
    check(set[sy](s, 1, 2), 22, "no delay 2");
    check(set[sy](s, 2, 0 -% 1), 22, "keep-alive -1");
    check(set[sy](s, 2, 32768), 22, "keep-alive past the most");
    check(set[sy](s, 3, 0), 22, "a buffer of none");
    check(set[sy](s, 4, 2147483648), 22, "a buffer past the most")
}
fn main[sy: Sys]() -> Int {
    let none = 9223372036854775807;
    let at: Array[8] u8 = array_repeat(0u8, 8);
    match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            try_all[sy](&l);
            match sys_run[sy](op_sockname(&l, 0, array_view_mut(&mut at))) { Ok(n) => (), Err(e) => event("sockname") };
            match sys_run[sy](op_connect(array_view(&at), none)) {
                Ok(c) => {
                    try_all[sy](&c);
                    match sys_run[sy](op_accept(&l, none)) {
                        Ok(s) => {
                            check(get[sy](&s, 1), 1, "no delay, its listener's");
                            check(get[sy](&s, 2), 7, "keep-alive, its listener's");
                            sys_run[sy](op_close(s));
                            ()
                        },
                        Err(e) => event("accept")
                    };
                    sys_run[sy](op_close(c));
                    ()
                },
                Err(e) => event("connect")
            };
            sys_run[sy](op_close(l));
            ()
        },
        Err(e) => event("listen")
    };
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(set[sy](&d, 1, 1), 88, "a directory");
            check(get[sy](&d, 1), 0 -% 88, "a directory, read");
            check(set[sy](&d, 9, 1), 22, "a directory, option 9");
            sys_run[sy](op_close(d));
            ()
        },
        Err(e) => event("cwd")
    };
    0
}
