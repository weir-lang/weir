fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r {
        Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
        Err(e) => e
    }
}
fn check(got: Int, want: Int, ok: Str) -> Unit {
    if got == want { event(ok) } else { event("wrong") }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let dot: Bytes[8] = bytes_new(8);
    put_str[p](&mut dot, 0, "d/./../f");
    let c0: Bytes[2] = bytes_new(2);
    put_str[p](&mut c0, 0, "c0");
    let x: Bytes[1] = bytes_new(1);
    put_str[p](&mut x, 0, "x");
    let abs: Bytes[3] = bytes_new(3);
    put_str[p](&mut abs, 0, "abs");
    let up: Bytes[4] = bytes_new(4);
    put_str[p](&mut up, 0, "d/up");
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(opened[sy](sys_run[sy](op_openat(&d, &dot, 1))), 0, "dot: opened");
            check(opened[sy](sys_run[sy](op_openat(&d, &c0, 1))), 0, "40 links: opened");
            check(opened[sy](sys_run[sy](op_openat(&d, &x, 1))), 40, "41 links: ELOOP");
            check(opened[sy](sys_run[sy](op_openat(&d, &abs, 1))), 18, "absolute link: EXDEV");
            check(opened[sy](sys_run[sy](op_openat(&d, &up, 1))), 0, "link up: opened");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
