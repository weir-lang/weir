fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r {
        Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
        Err(e) => e
    }
}
// 100 × the errno of opening `c0` (40 links) + that of `x` (41 links) + 1 if `big` gave a byte.
fn main[sy: Sys, p: Panic]() -> Int {
    let pad: Array[4096] u8 = array_repeat(0u8, 4096);
    let c0: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut c0), 0, "c0");
    let x: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut x), 0, "x");
    let big: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut big), 0, "big");
    let one: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let forty = opened[sy](sys_run[sy](op_openat(&d, array_view(&c0), 1, 0o644)));
            let more = opened[sy](sys_run[sy](op_openat(&d, array_view(&x), 1, 0o644)));
            let got = match sys_run[sy](op_openat(&d, array_view(&big), 1, 0o644)) {
                Ok(f) => {
                    let n = match sys_run[sy](op_read_at(&f, array_view_mut(&mut one), 0usize)) { Ok(k) => wrap<usize, Int>(k), Err(e) => 0 };
                    sys_run[sy](op_close(f));
                    n
                },
                Err(e) => 0
            };
            sys_run[sy](op_close(d));
            forty *% 100 +% more +% got
        },
        Err(e) => 0 -% e
    }
}
