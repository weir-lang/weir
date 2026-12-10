// corpus.md §5.R.8 A-fs-link-slash-sim ✅ R-Path clause 2 on the simulated tree, as Linux walks: a slash, `.` or `..` after a name needs a directory there (`ENOTDIR`), so does a link whose target ends in `/`, and a trailing slash follows a last link whatever the op. `op_readlinkat` answers `EINVAL` for what is no link, `EXDEV` for a `..` above its directory, and a creation's trailing slash is `EISDIR`.
// World: the simulated tree with a file `f`, a directory `sub` and links `fs` to `f/`, `ds` to `sub/`, `ld` to `sub`, `lf` to `f` and `dang` to a missing name.
//~ OUTCOME value 0
//~ TRACE made, link to f/ followed: ENOTDIR, opened: ENOTDIR, link to sub/ followed: a directory, f/.: ENOTDIR, f/..: ENOTDIR, readlink of .: EINVAL, of ..: EXDEV, of sub/..: EINVAL, of sub/.: EINVAL, of ld/: EINVAL, of dang/: ENOENT, of lf/: ENOTDIR, of lf: f, create f/: EISDIR, create new/: EISDIR, create f/x/: ENOTDIR
fn count(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn unit(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r { Ok(fd) => { sys_run[sy](op_close(fd)); 0 }, Err(e) => e }
}
fn check(ok: Bool, what: Str) -> Unit {
    if ok { event(what) } else { event("wrong") }
}
fn both(a: Bool, b: Bool) -> Bool {
    if a { b } else { false }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let f: Bytes[1] = bytes_new(1); put_str[p](&mut f, 0, "f");
    let fsl: Bytes[2] = bytes_new(2); put_str[p](&mut fsl, 0, "f/");
    let sub: Bytes[3] = bytes_new(3); put_str[p](&mut sub, 0, "sub");
    let subsl: Bytes[4] = bytes_new(4); put_str[p](&mut subsl, 0, "sub/");
    let fs: Bytes[2] = bytes_new(2); put_str[p](&mut fs, 0, "fs");
    let ds: Bytes[2] = bytes_new(2); put_str[p](&mut ds, 0, "ds");
    let ld: Bytes[2] = bytes_new(2); put_str[p](&mut ld, 0, "ld");
    let lds: Bytes[3] = bytes_new(3); put_str[p](&mut lds, 0, "ld/");
    let lf: Bytes[2] = bytes_new(2); put_str[p](&mut lf, 0, "lf");
    let lfs: Bytes[3] = bytes_new(3); put_str[p](&mut lfs, 0, "lf/");
    let dang: Bytes[4] = bytes_new(4); put_str[p](&mut dang, 0, "dang");
    let dangs: Bytes[5] = bytes_new(5); put_str[p](&mut dangs, 0, "dang/");
    let nothing: Bytes[7] = bytes_new(7); put_str[p](&mut nothing, 0, "nothing");
    let dot: Bytes[1] = bytes_new(1); put_str[p](&mut dot, 0, ".");
    let dd: Bytes[2] = bytes_new(2); put_str[p](&mut dd, 0, "..");
    let fdot: Bytes[3] = bytes_new(3); put_str[p](&mut fdot, 0, "f/.");
    let fdd: Bytes[4] = bytes_new(4); put_str[p](&mut fdd, 0, "f/..");
    let subdd: Bytes[6] = bytes_new(6); put_str[p](&mut subdd, 0, "sub/..");
    let subd: Bytes[5] = bytes_new(5); put_str[p](&mut subd, 0, "sub/.");
    let news: Bytes[4] = bytes_new(4); put_str[p](&mut news, 0, "new/");
    let fxs: Bytes[4] = bytes_new(4); put_str[p](&mut fxs, 0, "f/x/");
    let rec: Bytes[128] = bytes_new(128);
    let b: Bytes[16] = bytes_new(16);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let made = opened[sy](sys_run[sy](op_openat(&d, &f, 6)))
                +% unit(sys_run[sy](op_mkdirat(&d, &sub)))
                +% unit(sys_run[sy](op_symlinkat(&d, &fsl, &fs)))
                +% unit(sys_run[sy](op_symlinkat(&d, &subsl, &ds)))
                +% unit(sys_run[sy](op_symlinkat(&d, &sub, &ld)))
                +% unit(sys_run[sy](op_symlinkat(&d, &f, &lf)))
                +% unit(sys_run[sy](op_symlinkat(&d, &nothing, &dang)));
            check(made == 0, "made");
            check(count(sys_run[sy](op_statat(&d, &fs, 1, &mut rec))) == 0 -% 20, "link to f/ followed: ENOTDIR");
            check(opened[sy](sys_run[sy](op_openat(&d, &fs, 1))) == 20, "opened: ENOTDIR");
            let r = count(sys_run[sy](op_statat(&d, &ds, 1, &mut rec)));
            check(both(r == 128, from<u32, Int>(load_le<u32>[p](&rec, 4usize)) == 16877), "link to sub/ followed: a directory");
            check(count(sys_run[sy](op_statat(&d, &fdot, 1, &mut rec))) == 0 -% 20, "f/.: ENOTDIR");
            check(count(sys_run[sy](op_statat(&d, &fdd, 1, &mut rec))) == 0 -% 20, "f/..: ENOTDIR");
            check(count(sys_run[sy](op_readlinkat(&d, &dot, &mut b))) == 0 -% 22, "readlink of .: EINVAL");
            check(count(sys_run[sy](op_readlinkat(&d, &dd, &mut b))) == 0 -% 18, "of ..: EXDEV");
            check(count(sys_run[sy](op_readlinkat(&d, &subdd, &mut b))) == 0 -% 22, "of sub/..: EINVAL");
            check(count(sys_run[sy](op_readlinkat(&d, &subd, &mut b))) == 0 -% 22, "of sub/.: EINVAL");
            check(count(sys_run[sy](op_readlinkat(&d, &lds, &mut b))) == 0 -% 22, "of ld/: EINVAL");
            check(count(sys_run[sy](op_readlinkat(&d, &dangs, &mut b))) == 0 -% 2, "of dang/: ENOENT");
            check(count(sys_run[sy](op_readlinkat(&d, &lfs, &mut b))) == 0 -% 20, "of lf/: ENOTDIR");
            let n = count(sys_run[sy](op_readlinkat(&d, &lf, &mut b)));
            check(both(n == 1, match byte_get(&b, 0usize) { Some(c) => c == 102u8, None => false }), "of lf: f");
            check(opened[sy](sys_run[sy](op_openat(&d, &fsl, 6))) == 21, "create f/: EISDIR");
            check(opened[sy](sys_run[sy](op_openat(&d, &news, 6))) == 21, "create new/: EISDIR");
            check(opened[sy](sys_run[sy](op_openat(&d, &fxs, 6))) == 20, "create f/x/: ENOTDIR");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
