// corpus.md §5.K.196 A-mut-gate-fs-open-flags ✅ R-Path: `op_openat`'s flags are `EINVAL` when they name an unknown bit, read or write neither, `CREATE` or `TRUNC` without `WRITE`, `EXCL` without `CREATE`, or `DIR` beside `WRITE`, `CREATE`, `TRUNC` or `EXCL`; `READ | WRITE | CREATE` and `READ` open
// (kills `src/interp/files.rs:62:9`, `63:21`, `63:33`, `63:44`, `65:34`, `65:48` and `65:73: replace || with && in open_flags`, as of 84896eb4, under each of which some of these flags opened the file or answered another errno) World: the simulated tree.
//~ OUTCOME value 0
//~ TRACE read write create, read, none: EINVAL, create without write: EINVAL, trunc without write: EINVAL, excl without create: EINVAL, unknown bit: EINVAL, dir write: EINVAL, dir create: EINVAL, dir trunc: EINVAL, dir excl: EINVAL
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
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 7, 0o644))), 0, "read write create");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 1, 0o644))), 0, "read");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 0, 0o644))), 22, "none: EINVAL");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 5, 0o644))), 22, "create without write: EINVAL");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 9, 0o644))), 22, "trunc without write: EINVAL");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 19, 0o644))), 22, "excl without create: EINVAL");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 129, 0o644))), 22, "unknown bit: EINVAL");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 34, 0o644))), 22, "dir write: EINVAL");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 36, 0o644))), 22, "dir create: EINVAL");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 40, 0o644))), 22, "dir trunc: EINVAL");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 48, 0o644))), 22, "dir excl: EINVAL");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
