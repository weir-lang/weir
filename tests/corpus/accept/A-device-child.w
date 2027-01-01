// corpus.md §5.R.8 A-device-child ✅ A child descriptor answers its records in the order of their instants, its outputs' bytes and then its end, again and again; the pipe handed out has its bytes and its end; a signal after the end is `ESRCH` (3), a record cut short, a stream that is no pipe and signal 0 are `EINVAL` (22), a file with no execute bit is `EACCES` (13), one that is no program `ENOEXEC` (8), a send to a child `ENOTSOCK` (88) and a receive past its deadline `ETIMEDOUT` (110)
// World: the simulated tree, whose programs are scripts (systems.md §28.1).
//~ OUTCOME value 0
//~ TRACE
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn made[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
}
fn done(r: Result<Unit, Int>) -> Int { match r { Ok(u) => 0, Err(e) => e } }
fn put[sy: Sys](d: &Fd, name: &Slice u8, text: &Slice u8, mode: Int) -> Unit {
    match sys_run[sy](op_openat(d, name, 6, mode)) {
        Ok(f) => { sys_run[sy](op_write_at(&f, text, 0usize)); sys_run[sy](op_close(f)); () },
        Err(e) => event("put")
    }
}
// The first bytes of the record or of the pipe's as a number, 1000 and the errno, or 2000 and its
// length where that is less than 3.
fn next[sy: Sys](c: &Fd, until: Int) -> Int {
    let b: Array[16] u8 = array_repeat(0u8, 16);
    match sys_run[sy](op_recv(c, array_view_mut(&mut b), until)) {
        Ok(n) => if n < 3usize { 2000 +% wrap<usize, Int>(n) } else {
            from<u8, Int>(byte_at(array_view(&b), 0usize)) *% 100 +% from<u8, Int>(byte_at(array_view(&b), 1usize))
        },
        Err(e) => 1000 +% e
    }
}
fn starts[sy: Sys](d: &Fd, name: &Slice u8, spec: &Slice u8) -> Int {
    match sys_run[sy](op_openat(d, name, 1, 0)) {
        Ok(p) => {
            let r = made[sy](sys_run[sy](op_spawn(&p, d, spec)));
            sys_run[sy](op_close(p));
            r
        },
        Err(e) => 0 -% e
    }
}
fn talks[sy: Sys](c: &Fd) -> Unit {
    let none = 9223372036854775807;
    match sys_run[sy](op_child_pipe(c, 2)) {
        Ok(p) => {
            check(next[sy](c, none), 211, "its output, 111");
            check(next[sy](c, 5), 1110, "late");
            check(next[sy](c, none), 3, "its end");
            check(next[sy](c, none), 3, "its end again");
            check(next[sy](&p, none), 9898, "its errors");
            check(next[sy](&p, none), 2000, "the end of its errors");
            sys_run[sy](op_close(p));
            ()
        },
        Err(e) => event("no pipe")
    };
    check(made[sy](sys_run[sy](op_child_pipe(c, 2))), 22, "a pipe twice");
    check(made[sy](sys_run[sy](op_child_pipe(c, 0))), 22, "no pipe of its input");
    check(done(sys_run[sy](op_kill(c, 15))), 3, "a signal to none");
    check(done(sys_run[sy](op_kill(c, 0))), 22, "signal 0");
    check(match sys_run[sy](op_send(c, b"x", none)) { Ok(n) => 0, Err(e) => e }, 88, "a send")
}
fn main[sy: Sys]() -> Int {
    let spec = b"\x00\x01\x02\x02\x01\x00\x00\x00\x00\x00\x00\x00p\x00";
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            put[sy](&d, b"p", b"#!sim\nout ooo\nerr bbb\nsleep 9\nexit 3\n", 493);
            put[sy](&d, b"data", b"#!sim\n", 420);
            put[sy](&d, b"junk", b"junk", 493);
            check(starts[sy](&d, b"data", spec), 13, "no execute bit");
            check(starts[sy](&d, b"junk", spec), 8, "no program");
            check(starts[sy](&d, b"p", b"\x00\x01\x02\x02\x01\x00\x00\x00\x00\x00\x00\x00p"), 22, "cut short");
            check(starts[sy](&d, b"p", b"\x00\x01\x03\x02\x01\x00\x00\x00\x00\x00\x00\x00p\x00"), 22, "no such stream");
            match sys_run[sy](op_openat(&d, b"p", 1, 0)) {
                Ok(p) => {
                    match sys_run[sy](op_spawn(&p, &d, spec)) {
                        Ok(c) => { talks[sy](&c); sys_run[sy](op_close(c)); () },
                        Err(e) => event("no child")
                    };
                    sys_run[sy](op_close(p));
                    ()
                },
                Err(e) => event("no program")
            };
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
