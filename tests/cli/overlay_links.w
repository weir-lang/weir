fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r {
        Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
        Err(e) => e
    }
}
// 100 × the errno of opening `c0` (40 links) + that of `x` (41 links) + 1 if `big` gave a byte.
fn main[sy: Sys, p: Panic]() -> Int {
    let pad: Bytes[4096] = bytes_new(4096);
    let c0: Bytes[2] = bytes_new(2);
    put_str[p](&mut c0, 0, "c0");
    let x: Bytes[1] = bytes_new(1);
    put_str[p](&mut x, 0, "x");
    let big: Bytes[3] = bytes_new(3);
    put_str[p](&mut big, 0, "big");
    let one: Bytes[1] = bytes_new(1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let forty = opened[sy](sys_run[sy](op_openat(&d, &c0, 1)));
            let more = opened[sy](sys_run[sy](op_openat(&d, &x, 1)));
            let got = match sys_run[sy](op_openat(&d, &big, 1)) {
                Ok(f) => {
                    let n = match sys_run[sy](op_read_at(&f, &mut one, 0usize)) { Ok(k) => wrap<usize, Int>(k), Err(e) => 0 };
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
