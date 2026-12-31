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
    let dot: Array[8] u8 = array_repeat(0u8, 8);
    put_str[p](array_view_mut(&mut dot), 0, "d/./../f");
    let c0: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut c0), 0, "c0");
    let x: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut x), 0, "x");
    let abs: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut abs), 0, "abs");
    let up: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut up), 0, "d/up");
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&dot), 1, 0o644))), 0, "dot: opened");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&c0), 1, 0o644))), 0, "40 links: opened");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&x), 1, 0o644))), 40, "41 links: ELOOP");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&abs), 1, 0o644))), 18, "absolute link: EXDEV");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&up), 1, 0o644))), 0, "link up: opened");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
