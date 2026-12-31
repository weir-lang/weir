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
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    let l: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut l), 0, "l");
    let lp: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut lp), 0, "loop");
    let abs: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut abs), 0, "/f");
    let up: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut up), 0, "../x");
    let out: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut out), 0, "out");
    let gone: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut gone), 0, "gone");
    let nothing: Array[7] u8 = array_repeat(0u8, 7);
    put_str[p](array_view_mut(&mut nothing), 0, "nothing");
    let data: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut data), 0, "abc");
    let back: Array[3] u8 = array_repeat(0u8, 3);
    let two: Array[2] u8 = array_repeat(0u8, 2);
    let one: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            match sys_run[sy](op_openat(&d, array_view(&f), 6, 0o644)) {
                Ok(fd) => {
                    let w = sys_run[sy](op_write_at(&fd, array_view(&data), 0usize));
                    sys_run[sy](op_close(fd));
                    ()
                },
                Err(e) => event("wrong")
            };
            check(unit(sys_run[sy](op_symlinkat(&d, array_view(&f), array_view(&l)))) == 0, "made");
            let n = count(sys_run[sy](op_readlinkat(&d, array_view(&l), array_view_mut(&mut two))));
            check(both(n == 1, match byte_get(array_view(&two), 0) { Some(b) => b == 102u8, None => false }), "read back: f");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&l), array_view_mut(&mut one)))) == 0 -% 34, "no spare byte: ERANGE");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&f), array_view_mut(&mut two)))) == 0 -% 22, "a file: EINVAL");
            let lslash: Array[2] u8 = array_repeat(0u8, 2);
            put_str[p](array_view_mut(&mut lslash), 0, "l/");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&lslash), array_view_mut(&mut two)))) == 0 -% 20, "link slash: ENOTDIR");
            let read = match sys_run[sy](op_openat(&d, array_view(&l), 1, 0o644)) {
                Ok(fd) => {
                    let n = count(sys_run[sy](op_read_at(&fd, array_view_mut(&mut back), 0usize)));
                    sys_run[sy](op_close(fd));
                    n
                },
                Err(e) => 0 -% e
            };
            check(both(read == 3, match byte_get(array_view(&back), 2) { Some(b) => b == 99u8, None => false }), "followed: abc");
            let looped = unit(sys_run[sy](op_symlinkat(&d, array_view(&lp), array_view(&lp))));
            check(both(looped == 0, opened[sy](sys_run[sy](op_openat(&d, array_view(&lp), 1, 0o644))) == 40), "loop: ELOOP");
            check(unit(sys_run[sy](op_symlinkat(&d, array_view(&abs), array_view(&gone)))) == 18, "absolute: EXDEV");
            check(unit(sys_run[sy](op_symlinkat(&d, array_view(&up), array_view(&out)))) == 0, "out made");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&out), 1, 0o644))) == 18, "out followed: EXDEV");
            let dangling = unit(sys_run[sy](op_symlinkat(&d, array_view(&nothing), array_view(&gone))));
            check(both(dangling == 0, opened[sy](sys_run[sy](op_openat(&d, array_view(&gone), 1, 0o644))) == 2), "dangling: ENOENT");
            check(unit(sys_run[sy](op_mkdirat(&d, array_view(&l), 0o755))) == 17, "taken: EEXIST");
            check(unit(sys_run[sy](op_removeat(&d, array_view(&l)))) == 0, "link removed");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 1, 0o644))) == 0, "target kept");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
