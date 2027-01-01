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
    let f: Array[1] u8 = array_repeat(0u8, 1); put_str[p](array_view_mut(&mut f), 0, "f");
    let fsl: Array[2] u8 = array_repeat(0u8, 2); put_str[p](array_view_mut(&mut fsl), 0, "f/");
    let sub: Array[3] u8 = array_repeat(0u8, 3); put_str[p](array_view_mut(&mut sub), 0, "sub");
    let subsl: Array[4] u8 = array_repeat(0u8, 4); put_str[p](array_view_mut(&mut subsl), 0, "sub/");
    let fs: Array[2] u8 = array_repeat(0u8, 2); put_str[p](array_view_mut(&mut fs), 0, "fs");
    let ds: Array[2] u8 = array_repeat(0u8, 2); put_str[p](array_view_mut(&mut ds), 0, "ds");
    let ld: Array[2] u8 = array_repeat(0u8, 2); put_str[p](array_view_mut(&mut ld), 0, "ld");
    let lds: Array[3] u8 = array_repeat(0u8, 3); put_str[p](array_view_mut(&mut lds), 0, "ld/");
    let lf: Array[2] u8 = array_repeat(0u8, 2); put_str[p](array_view_mut(&mut lf), 0, "lf");
    let lfs: Array[3] u8 = array_repeat(0u8, 3); put_str[p](array_view_mut(&mut lfs), 0, "lf/");
    let dang: Array[4] u8 = array_repeat(0u8, 4); put_str[p](array_view_mut(&mut dang), 0, "dang");
    let dangs: Array[5] u8 = array_repeat(0u8, 5); put_str[p](array_view_mut(&mut dangs), 0, "dang/");
    let nothing: Array[7] u8 = array_repeat(0u8, 7); put_str[p](array_view_mut(&mut nothing), 0, "nothing");
    let dot: Array[1] u8 = array_repeat(0u8, 1); put_str[p](array_view_mut(&mut dot), 0, ".");
    let dd: Array[2] u8 = array_repeat(0u8, 2); put_str[p](array_view_mut(&mut dd), 0, "..");
    let fdot: Array[3] u8 = array_repeat(0u8, 3); put_str[p](array_view_mut(&mut fdot), 0, "f/.");
    let fdd: Array[4] u8 = array_repeat(0u8, 4); put_str[p](array_view_mut(&mut fdd), 0, "f/..");
    let subdd: Array[6] u8 = array_repeat(0u8, 6); put_str[p](array_view_mut(&mut subdd), 0, "sub/..");
    let subd: Array[5] u8 = array_repeat(0u8, 5); put_str[p](array_view_mut(&mut subd), 0, "sub/.");
    let news: Array[4] u8 = array_repeat(0u8, 4); put_str[p](array_view_mut(&mut news), 0, "new/");
    let fxs: Array[4] u8 = array_repeat(0u8, 4); put_str[p](array_view_mut(&mut fxs), 0, "f/x/");
    let rec: Array[128] u8 = array_repeat(0u8, 128);
    let b: Array[16] u8 = array_repeat(0u8, 16);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let made = opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 6, 0o644)))
                +% unit(sys_run[sy](op_mkdirat(&d, array_view(&sub), 0o755)))
                +% unit(sys_run[sy](op_symlinkat(&d, array_view(&fsl), array_view(&fs))))
                +% unit(sys_run[sy](op_symlinkat(&d, array_view(&subsl), array_view(&ds))))
                +% unit(sys_run[sy](op_symlinkat(&d, array_view(&sub), array_view(&ld))))
                +% unit(sys_run[sy](op_symlinkat(&d, array_view(&f), array_view(&lf))))
                +% unit(sys_run[sy](op_symlinkat(&d, array_view(&nothing), array_view(&dang))));
            check(made == 0, "made");
            check(count(sys_run[sy](op_statat(&d, array_view(&fs), 1, array_view_mut(&mut rec)))) == 0 -% 20, "link to f/ followed: ENOTDIR");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&fs), 1, 0o644))) == 20, "opened: ENOTDIR");
            let r = count(sys_run[sy](op_statat(&d, array_view(&ds), 1, array_view_mut(&mut rec))));
            check(both(r == 128, from<u32, Int>(load_le<u32>[p](array_view(&rec), 4usize)) == 16877), "link to sub/ followed: a directory");
            check(count(sys_run[sy](op_statat(&d, array_view(&fdot), 1, array_view_mut(&mut rec)))) == 0 -% 20, "f/.: ENOTDIR");
            check(count(sys_run[sy](op_statat(&d, array_view(&fdd), 1, array_view_mut(&mut rec)))) == 0 -% 20, "f/..: ENOTDIR");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&dot), array_view_mut(&mut b)))) == 0 -% 22, "readlink of .: EINVAL");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&dd), array_view_mut(&mut b)))) == 0 -% 18, "of ..: EXDEV");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&subdd), array_view_mut(&mut b)))) == 0 -% 22, "of sub/..: EINVAL");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&subd), array_view_mut(&mut b)))) == 0 -% 22, "of sub/.: EINVAL");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&lds), array_view_mut(&mut b)))) == 0 -% 22, "of ld/: EINVAL");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&dangs), array_view_mut(&mut b)))) == 0 -% 2, "of dang/: ENOENT");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&lfs), array_view_mut(&mut b)))) == 0 -% 20, "of lf/: ENOTDIR");
            let n = count(sys_run[sy](op_readlinkat(&d, array_view(&lf), array_view_mut(&mut b))));
            check(both(n == 1, match byte_get(array_view(&b), 0usize) { Some(c) => c == 102u8, None => false }), "of lf: f");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&fsl), 6, 0o644))) == 21, "create f/: EISDIR");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&news), 6, 0o644))) == 21, "create new/: EISDIR");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&fxs), 6, 0o644))) == 20, "create f/x/: ENOTDIR");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
