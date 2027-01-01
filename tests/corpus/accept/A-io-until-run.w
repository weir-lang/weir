// corpus.md §5.R.8 A-io-until-run ✅ A wait's `until` (R-Device clause 10) under `sys_run`: with nothing to complete it an `op_recv`, `op_accept` or `op_poll` answers `ETIMEDOUT` (110) once the clock is at the deadline, not before, and one whose deadline is past does at once; an op that can complete does whatever its deadline, one past included, and what a timed-out wait left waits for the next: no byte and no connection is lost. `sys_try` never waits, so it answers `None` whatever the deadline
// Alike on every device: the port is one the device picks, and the clock is compared, not told.
//~ OUTCOME value 0
fn made[sy: Sys](r: Result<Fd, Int>, what: Str) -> Int {
    match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
}
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn ready(r: Result<Int, Int>) -> Int { match r { Ok(n) => n, Err(e) => 0 -% e } }
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn check_that(ok: Bool, what: Str) -> Unit { if ok { () } else { event(what) } }
fn soon[sy: Sys]() -> Int { sys_run[sy](op_now()) +% 3000000 }
fn at_least[sy: Sys](until: Int, what: Str) -> Unit { check_that(sys_run[sy](op_now()) >= until, what) }
// `l` listens at `at`; no connection waits there.
fn waits[sy: Sys](l: &Fd, at: &Slice u8) -> Unit {
    let none = 9223372036854775807;
    let t0 = soon[sy]();
    check(made[sy](sys_run[sy](op_accept(l, t0)), "accept"), 110, "accept of nothing");
    at_least[sy](t0, "accept before its deadline");
    check(made[sy](sys_run[sy](op_accept(l, 0)), "accept"), 110, "accept until 0");
    check(made[sy](sys_run[sy](op_accept(l, 0 -% 9223372036854775807)), "accept"), 110, "accept long ago");
    let t1 = soon[sy]();
    check(ready(sys_run[sy](op_poll(l, 1, t1))), 0 -% 110, "poll of a listener");
    at_least[sy](t1, "poll before its deadline");
    match sys_run[sy](op_connect(at, soon[sy]())) {
        Ok(c) => {
            check(ready(sys_run[sy](op_poll(l, 1, 0))), 1, "poll of a connection");
            match sys_run[sy](op_accept(l, 0)) {
                Ok(s) => {
                    talks[sy](&c, &s);
                    sys_run[sy](op_close(s));
                    ()
                },
                Err(e) => event("accept of a connection")
            };
            sys_run[sy](op_close(c));
            ()
        },
        Err(e) => event("connect")
    }
}
// `c` and `s` are the ends of a connection.
fn talks[sy: Sys](c: &Fd, s: &Fd) -> Unit {
    let none = 9223372036854775807;
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let t0 = soon[sy]();
    check(count(sys_run[sy](op_recv(s, array_view_mut(&mut b), t0))), 0 -% 110, "recv of nothing");
    at_least[sy](t0, "recv before its deadline");
    match sys_try[sy](op_recv(s, array_view_mut(&mut b), 0)) {
        Some(r) => event("try of nothing"),
        None => ()
    };
    check(ready(sys_run[sy](op_poll(c, 5, soon[sy]()))), 4, "poll of a connection's output");
    check(count(sys_run[sy](op_send(c, b"hello", 0))), 5, "send until 0");
    check(ready(sys_run[sy](op_poll(s, 1, soon[sy]()))), 1, "poll of bytes");
    check(ready(sys_run[sy](op_poll(s, 5, none))), 5, "poll of both");
    check(count(sys_run[sy](op_recv(s, array_view_mut(&mut b), 0))), 5, "recv until 0");
    check(count(sys_run[sy](op_send(c, b"again", soon[sy]()))), 5, "send");
    check(count(sys_run[sy](op_recv(s, array_view_mut(&mut b), soon[sy]()))), 5, "recv");
    // The end of the stream completes a wait too.
    match sys_run[sy](op_shutdown(c, 1)) { Ok(u) => (), Err(e) => event("shutdown") };
    check(ready(sys_run[sy](op_poll(s, 1, soon[sy]()))), 1, "poll at the end");
    check(count(sys_run[sy](op_recv(s, array_view_mut(&mut b), soon[sy]()))), 0, "recv at the end");
    match sys_run[sy](op_shutdown(s, 1)) { Ok(u) => (), Err(e) => event("shutdown") };
    // Both directions over: a hang-up, which a poll answers unasked.
    check(ready(sys_run[sy](op_poll(s, 4, soon[sy]()))), 20, "poll of what hung up")
}
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            let at: Array[8] u8 = array_repeat(0u8, 8);
            check(count(sys_run[sy](op_sockname(&l, 0, array_view_mut(&mut at)))), 8, "sockname");
            waits[sy](&l, array_view(&at));
            sys_run[sy](op_close(l));
            0
        },
        Err(e) => e
    }
}
