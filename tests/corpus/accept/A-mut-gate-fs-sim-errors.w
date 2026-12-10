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
    let f: Bytes[1] = bytes_new(1);
    put_str[p](&mut f, 0, "f");
    let fs: Bytes[2] = bytes_new(2);
    put_str[p](&mut fs, 0, "f/");
    let d: Bytes[1] = bytes_new(1);
    put_str[p](&mut d, 0, "d");
    let ds: Bytes[2] = bytes_new(2);
    put_str[p](&mut ds, 0, "d/");
    let e: Bytes[1] = bytes_new(1);
    put_str[p](&mut e, 0, "e");
    let es: Bytes[2] = bytes_new(2);
    put_str[p](&mut es, 0, "e/");
    let dx: Bytes[3] = bytes_new(3);
    put_str[p](&mut dx, 0, "d/x");
    let g: Bytes[1] = bytes_new(1);
    put_str[p](&mut g, 0, "g");
    let gs: Bytes[2] = bytes_new(2);
    put_str[p](&mut gs, 0, "g/");
    let dot: Bytes[1] = bytes_new(1);
    put_str[p](&mut dot, 0, ".");
    let ddd: Bytes[4] = bytes_new(4);
    put_str[p](&mut ddd, 0, "d/..");
    let dsub: Bytes[3] = bytes_new(3);
    put_str[p](&mut dsub, 0, "d/s");
    let h: Bytes[1] = bytes_new(1);
    put_str[p](&mut h, 0, "h");
    let nf: Bytes[3] = bytes_new(3);
    put_str[p](&mut nf, 0, "nf/");
    let u: Bytes[1] = bytes_new(1);
    put_str[p](&mut u, 0, "u");
    let uz: Bytes[3] = bytes_new(3);
    put_str[p](&mut uz, 0, "u/z");
    let dk: Bytes[3] = bytes_new(3);
    put_str[p](&mut dk, 0, "d/k");
    let ds2: Bytes[3] = bytes_new(3);
    put_str[p](&mut ds2, 0, "d/s");
    let dst: Bytes[5] = bytes_new(5);
    put_str[p](&mut dst, 0, "d/s/t");
    let r: Bytes[1] = bytes_new(1);
    put_str[p](&mut r, 0, "r");
    let z: Bytes[1] = bytes_new(1);
    put_str[p](&mut z, 0, "z");
    match sys_run[sy](op_cwd()) {
        Ok(c) => {
            check(unit(sys_run[sy](op_mkdirat(&c, &d))), 0, "mkdir d");
            check(res[sy](sys_run[sy](op_openat(&c, &f, 6))), 0, "create f");
            check(res[sy](sys_run[sy](op_openat(&c, &g, 6))), 0, "create g");
            check(res[sy](sys_run[sy](op_openat(&c, &dx, 6))), 0, "create d/x");
            check(unit(sys_run[sy](op_mkdirat(&c, &e))), 0, "mkdir e");
            check(unit(sys_run[sy](op_mkdirat(&c, &u))), 0, "mkdir u");
            check(res[sy](sys_run[sy](op_openat(&c, &nf, 6))), 21, "absent slash: EISDIR");
            check(res[sy](sys_run[sy](op_openat(&c, &d, 3))), 21, "dir write: EISDIR");
            check(res[sy](sys_run[sy](op_openat(&c, &f, 33))), 20, "file as dir: ENOTDIR");
            check(res[sy](sys_run[sy](op_openat(&c, &fs, 1))), 20, "file slash: ENOTDIR");
            check(unit(sys_run[sy](op_removeat(&c, &nf))), 2, "remove absent slash: ENOENT");
            check(unit(sys_run[sy](op_renameat(&c, &dot, &h))), 22, "rename dot: EINVAL");
            check(unit(sys_run[sy](op_renameat(&c, &fs, &h))), 20, "rename file slash: ENOTDIR");
            check(unit(sys_run[sy](op_renameat(&c, &f, &gs))), 20, "rename to slash: ENOTDIR");
            check(unit(sys_run[sy](op_renameat(&c, &d, &dsub))), 22, "dir into itself: EINVAL");
            check(unit(sys_run[sy](op_renameat(&c, &f, &f))), 0, "onto itself");
            check(unit(sys_run[sy](op_renameat(&c, &f, &d))), 21, "file onto dir: EISDIR");
            check(unit(sys_run[sy](op_renameat(&c, &e, &g))), 20, "dir onto file: ENOTDIR");
            check(unit(sys_run[sy](op_renameat(&c, &e, &d))), 39, "onto full dir: ENOTEMPTY");
            check(unit(sys_run[sy](op_renameat(&c, &e, &u))), 0, "onto empty dir");
            check(unit(sys_run[sy](op_renameat(&c, &f, &uz))), 0, "into the moved dir");
            let names: Bytes[1] = bytes_new(1);
            check(count(sys_run[sy](op_list(&c, &mut names, 0usize))), 0 -% 34, "list small: ERANGE");
            let wide: Bytes[6] = bytes_new(6);
            check(count(sys_run[sy](op_list(&c, &mut wide, 0usize))), 2, "list two exactly");
            check(count(sys_run[sy](op_list(&c, &mut wide, 9usize))), 0, "list past the end");
            match sys_run[sy](op_openat(&c, &d, 33)) {
                Ok(dd) => {
                    let buf: Bytes[1] = bytes_new(1);
                    check(count(sys_run[sy](op_read_at(&dd, &mut buf, 0usize))), 0 -% 21, "read dir: EISDIR");
                    check(count(sys_run[sy](op_write_at(&dd, &buf, 0usize))), 0 -% 9, "write dir: EBADF");
                    sys_run[sy](op_close(dd));
                    ()
                },
                Err(x) => event("wrong")
            };
            check(unit(sys_run[sy](op_mkdirat(&c, &ds2))), 0, "mkdir d/s");
            check(unit(sys_run[sy](op_renameat(&c, &d, &dst))), 22, "dir below itself: EINVAL");
            check(unit(sys_run[sy](op_mkdirat(&c, &r))), 0, "mkdir r");
            match sys_run[sy](op_openat(&c, &r, 33)) {
                Ok(rd) => {
                    check(unit(sys_run[sy](op_removeat(&c, &r))), 0, "remove r");
                    check(res[sy](sys_run[sy](op_openat(&rd, &z, 6))), 2, "create in removed: ENOENT");
                    sys_run[sy](op_close(rd));
                    ()
                },
                Err(x) => event("wrong")
            };
            let one: Bytes[1] = bytes_new(1);
            let ok = 0;
            for i in 0..20 {
                match sys_run[sy](op_openat(&c, &z, 6)) {
                    Ok(fd) => {
                        let wrote = count(sys_run[sy](op_write_at(&fd, &one, 16777215usize)));
                        sys_run[sy](op_close(fd));
                        let gone = unit(sys_run[sy](op_removeat(&c, &z)));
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
