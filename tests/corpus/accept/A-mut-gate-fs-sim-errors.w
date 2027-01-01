// corpus.md §5.K.196 A-mut-gate-fs-sim-errors ✅ R-Path: the simulated tree's errnos for opens, removes, renames, listings and positional ops on a directory: a missing path with a trailing slash, a directory opened for writing, a file opened as or through a directory, `.` or a directory renamed below itself, a file renamed with a trailing slash or onto a directory, a directory onto a file or a non-empty directory, a listing too small for its first name, a read or write of a directory descriptor, a creation in a removed directory; and twenty 16-megabyte files (a byte written past the end) made and removed in turn, each giving its bytes back
// (kills, as of 84896eb4, `src/interp/files.rs` `1026:26`, `1026:39` ×2, `1026:43` ×2, `1033:29` (`fs_list`), `1054:48` (`positional_err`), `632:9` (`linked`), `668:20`, `673:26` (`set_linked`, the memory limit), `791:35`, `792:37`, `817:35`, `819:36`, `819:42` (`sim_open`), `914:29` (`fs_rename`), `932:12`, `932:32`, `943:51`, `952:17`, `953:17`, `954:40` ×3 (`sim_rename`): each answered another errno, listed past the buffer (an internal error) or ran out of memory) World: the simulated tree.
//~ OUTCOME value 0
//~ TRACE mkdir d, create f, create g, create d/x, mkdir e, mkdir u, absent slash: EISDIR, dir write: EISDIR, file as dir: ENOTDIR, file slash: ENOTDIR, remove absent slash: ENOENT, rename dot: EINVAL, rename file slash: ENOTDIR, rename to slash: ENOTDIR, dir into itself: EINVAL, onto itself, file onto dir: EISDIR, dir onto file: ENOTDIR, onto full dir: ENOTEMPTY, onto empty dir, into the moved dir, list small: ERANGE, list two exactly, list past the end, read dir: EISDIR, write dir: EBADF, mkdir d/s, dir below itself: EINVAL, mkdir r, remove r, create in removed: ENOENT, 20 16-megabyte files made and removed
fn res[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r {
        Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
        Err(e) => e
    }
}
fn unit(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
fn count(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn check(got: Int, want: Int, ok: Str) -> Unit {
    if got == want { event(ok) } else { event("wrong") }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    let fs: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut fs), 0, "f/");
    let d: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut d), 0, "d");
    let ds: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut ds), 0, "d/");
    let e: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut e), 0, "e");
    let es: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut es), 0, "e/");
    let dx: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut dx), 0, "d/x");
    let g: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut g), 0, "g");
    let gs: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut gs), 0, "g/");
    let dot: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut dot), 0, ".");
    let ddd: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut ddd), 0, "d/..");
    let dsub: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut dsub), 0, "d/s");
    let h: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut h), 0, "h");
    let nf: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut nf), 0, "nf/");
    let u: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut u), 0, "u");
    let uz: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut uz), 0, "u/z");
    let dk: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut dk), 0, "d/k");
    let ds2: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut ds2), 0, "d/s");
    let dst: Array[5] u8 = array_repeat(0u8, 5);
    put_str[p](array_view_mut(&mut dst), 0, "d/s/t");
    let r: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut r), 0, "r");
    let z: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut z), 0, "z");
    match sys_run[sy](op_cwd()) {
        Ok(c) => {
            check(unit(sys_run[sy](op_mkdirat(&c, array_view(&d), 0o755))), 0, "mkdir d");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&f), 6, 0o644))), 0, "create f");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&g), 6, 0o644))), 0, "create g");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&dx), 6, 0o644))), 0, "create d/x");
            check(unit(sys_run[sy](op_mkdirat(&c, array_view(&e), 0o755))), 0, "mkdir e");
            check(unit(sys_run[sy](op_mkdirat(&c, array_view(&u), 0o755))), 0, "mkdir u");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&nf), 6, 0o644))), 21, "absent slash: EISDIR");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&d), 3, 0o644))), 21, "dir write: EISDIR");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&f), 33, 0o644))), 20, "file as dir: ENOTDIR");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&fs), 1, 0o644))), 20, "file slash: ENOTDIR");
            check(unit(sys_run[sy](op_removeat(&c, array_view(&nf)))), 2, "remove absent slash: ENOENT");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&dot), array_view(&h), 0))), 22, "rename dot: EINVAL");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&fs), array_view(&h), 0))), 20, "rename file slash: ENOTDIR");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&f), array_view(&gs), 0))), 20, "rename to slash: ENOTDIR");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&d), array_view(&dsub), 0))), 22, "dir into itself: EINVAL");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&f), array_view(&f), 0))), 0, "onto itself");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&f), array_view(&d), 0))), 21, "file onto dir: EISDIR");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&e), array_view(&g), 0))), 20, "dir onto file: ENOTDIR");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&e), array_view(&d), 0))), 39, "onto full dir: ENOTEMPTY");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&e), array_view(&u), 0))), 0, "onto empty dir");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&f), array_view(&uz), 0))), 0, "into the moved dir");
            let names: Array[1] u8 = array_repeat(0u8, 1);
            check(count(sys_run[sy](op_list(&c, array_view_mut(&mut names), 0usize))), 0 -% 34, "list small: ERANGE");
            let wide: Array[6] u8 = array_repeat(0u8, 6);
            check(count(sys_run[sy](op_list(&c, array_view_mut(&mut wide), 0usize))), 2, "list two exactly");
            check(count(sys_run[sy](op_list(&c, array_view_mut(&mut wide), 9usize))), 0, "list past the end");
            match sys_run[sy](op_openat(&c, array_view(&d), 33, 0o644)) {
                Ok(dd) => {
                    let buf: Array[1] u8 = array_repeat(0u8, 1);
                    check(count(sys_run[sy](op_read_at(&dd, array_view_mut(&mut buf), 0usize))), 0 -% 21, "read dir: EISDIR");
                    check(count(sys_run[sy](op_write_at(&dd, array_view(&buf), 0usize))), 0 -% 9, "write dir: EBADF");
                    sys_run[sy](op_close(dd));
                    ()
                },
                Err(x) => event("wrong")
            };
            check(unit(sys_run[sy](op_mkdirat(&c, array_view(&ds2), 0o755))), 0, "mkdir d/s");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&d), array_view(&dst), 0))), 22, "dir below itself: EINVAL");
            check(unit(sys_run[sy](op_mkdirat(&c, array_view(&r), 0o755))), 0, "mkdir r");
            match sys_run[sy](op_openat(&c, array_view(&r), 33, 0o644)) {
                Ok(rd) => {
                    check(unit(sys_run[sy](op_removeat(&c, array_view(&r)))), 0, "remove r");
                    check(res[sy](sys_run[sy](op_openat(&rd, array_view(&z), 6, 0o644))), 2, "create in removed: ENOENT");
                    sys_run[sy](op_close(rd));
                    ()
                },
                Err(x) => event("wrong")
            };
            let one: Array[1] u8 = array_repeat(0u8, 1);
            let ok = 0;
            for i in 0..20 {
                match sys_run[sy](op_openat(&c, array_view(&z), 6, 0o644)) {
                    Ok(fd) => {
                        let wrote = count(sys_run[sy](op_write_at(&fd, array_view(&one), 16777215usize)));
                        sys_run[sy](op_close(fd));
                        let gone = unit(sys_run[sy](op_removeat(&c, array_view(&z))));
                        if wrote +% gone == 1 { ok = ok +% 1 } else { () }
                    },
                    Err(x) => ()
                }
            };
            check(ok, 20, "20 16-megabyte files made and removed");
            sys_run[sy](op_close(c));
            0
        },
        Err(e) => e
    }
}
