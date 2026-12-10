// corpus.md §5.R.8 A-fs-symlink-sim ✅ R-Path: `op_symlinkat` makes a link on the simulated tree and `op_readlinkat` reads its target back, `ERANGE` without a byte to spare and `EINVAL` on a file; a walk follows it to the file. A link to itself is `ELOOP` at the 41st link followed, an absolute target `EXDEV` at the making, a target climbing out of the directory is made but `EXDEV` to follow, a dangling link opens `ENOENT`, a taken name is `EEXIST`, and removing a link leaves its target
// World: the simulated tree. `l` → `f`, `loop` → `loop`, `out` → `../x`, `gone` → `nothing`.
//~ OUTCOME value 0
//~ TRACE made, read back: f, no spare byte: ERANGE, a file: EINVAL, link slash: ENOTDIR, followed: abc, loop: ELOOP, absolute: EXDEV, out made, out followed: EXDEV, dangling: ENOENT, taken: EEXIST, link removed, target kept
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
fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r { Ok(fd) => { sys_run[sy](op_close(fd)); 0 }, Err(e) => e }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let f: Bytes[1] = bytes_new(1);
    put_str[p](&mut f, 0, "f");
    let l: Bytes[1] = bytes_new(1);
    put_str[p](&mut l, 0, "l");
    let lp: Bytes[4] = bytes_new(4);
    put_str[p](&mut lp, 0, "loop");
    let abs: Bytes[2] = bytes_new(2);
    put_str[p](&mut abs, 0, "/f");
    let up: Bytes[4] = bytes_new(4);
    put_str[p](&mut up, 0, "../x");
    let out: Bytes[3] = bytes_new(3);
    put_str[p](&mut out, 0, "out");
    let gone: Bytes[4] = bytes_new(4);
    put_str[p](&mut gone, 0, "gone");
    let nothing: Bytes[7] = bytes_new(7);
    put_str[p](&mut nothing, 0, "nothing");
    let data: Bytes[3] = bytes_new(3);
    put_str[p](&mut data, 0, "abc");
    let back: Bytes[3] = bytes_new(3);
    let two: Bytes[2] = bytes_new(2);
    let one: Bytes[1] = bytes_new(1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            match sys_run[sy](op_openat(&d, &f, 6)) {
                Ok(fd) => {
                    let w = sys_run[sy](op_write_at(&fd, &data, 0usize));
                    sys_run[sy](op_close(fd));
                    ()
                },
                Err(e) => event("wrong")
            };
            check(unit(sys_run[sy](op_symlinkat(&d, &f, &l))) == 0, "made");
            let n = count(sys_run[sy](op_readlinkat(&d, &l, &mut two)));
            check(both(n == 1, match byte_get(&two, 0) { Some(b) => b == 102u8, None => false }), "read back: f");
            check(count(sys_run[sy](op_readlinkat(&d, &l, &mut one))) == 0 -% 34, "no spare byte: ERANGE");
            check(count(sys_run[sy](op_readlinkat(&d, &f, &mut two))) == 0 -% 22, "a file: EINVAL");
            let lslash: Bytes[2] = bytes_new(2);
            put_str[p](&mut lslash, 0, "l/");
            check(count(sys_run[sy](op_readlinkat(&d, &lslash, &mut two))) == 0 -% 20, "link slash: ENOTDIR");
            let read = match sys_run[sy](op_openat(&d, &l, 1)) {
                Ok(fd) => {
                    let n = count(sys_run[sy](op_read_at(&fd, &mut back, 0usize)));
                    sys_run[sy](op_close(fd));
                    n
                },
                Err(e) => 0 -% e
            };
            check(both(read == 3, match byte_get(&back, 2) { Some(b) => b == 99u8, None => false }), "followed: abc");
            let looped = unit(sys_run[sy](op_symlinkat(&d, &lp, &lp)));
            check(both(looped == 0, opened[sy](sys_run[sy](op_openat(&d, &lp, 1))) == 40), "loop: ELOOP");
            check(unit(sys_run[sy](op_symlinkat(&d, &abs, &gone))) == 18, "absolute: EXDEV");
            check(unit(sys_run[sy](op_symlinkat(&d, &up, &out))) == 0, "out made");
            check(opened[sy](sys_run[sy](op_openat(&d, &out, 1))) == 18, "out followed: EXDEV");
            let dangling = unit(sys_run[sy](op_symlinkat(&d, &nothing, &gone)));
            check(both(dangling == 0, opened[sy](sys_run[sy](op_openat(&d, &gone, 1))) == 2), "dangling: ENOENT");
            check(unit(sys_run[sy](op_mkdirat(&d, &l))) == 17, "taken: EEXIST");
            check(unit(sys_run[sy](op_removeat(&d, &l))) == 0, "link removed");
            check(opened[sy](sys_run[sy](op_openat(&d, &f, 1))) == 0, "target kept");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
