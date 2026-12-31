// corpus.md §5.R.8 A-fs-beneath-sim ✅ R-Path clause 2: a path resolves beneath its directory operand: an absolute path and a `..` above it fail `EXDEV`, a `..` inside it resolves, a file as the directory operand is `ENOTDIR`, and an empty path, a NUL byte and a final `..` to remove answer `ENOENT`, `EINVAL`, `EINVAL`
// World: the simulated tree, which the corpus and surface harnesses run (the library's default world) and `WEIR_DEVICE=sim weir run` gives the CLI (decision 4186); a bare `weir run` reaches the host's working directory instead.
// `d/../f` names `f` beside `d` and opens it; `/f` and `../f` would leave the directory, so neither opens anything (`EXDEV`, 18). A descriptor of a file is no directory (`ENOTDIR`, 20). The same program under `weir run` in an empty directory answers the same (the host's resolution, decision 4132).
//~ OUTCOME value 0
//~ TRACE inside, absolute: EXDEV, above: EXDEV, through a file: ENOTDIR, empty: ENOENT, NUL: EINVAL, remove ..: EINVAL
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
    let dn: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut dn), 0, "d");
    let inside: Array[6] u8 = array_repeat(0u8, 6);
    put_str[p](array_view_mut(&mut inside), 0, "d/../f");
    let abs: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut abs), 0, "/f");
    let above: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut above), 0, "../f");
    let empty: Array[0] u8 = array_repeat(0u8, 0);
    let nul: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut nul), 0, "f");
    let up: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut up), 0, "..");
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let made = match sys_run[sy](op_mkdirat(&d, array_view(&dn), 0o755)) { Ok(u) => 0, Err(e) => e };
            let created = opened[sy](sys_run[sy](op_openat(&d, array_view(&f), 6, 0o644)));
            check(made +% created +% opened[sy](sys_run[sy](op_openat(&d, array_view(&inside), 1, 0o644))), 0, "inside");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&abs), 1, 0o644))), 18, "absolute: EXDEV");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&above), 1, 0o644))), 18, "above: EXDEV");
            let through = match sys_run[sy](op_openat(&d, array_view(&f), 1, 0o644)) {
                Ok(fd) => {
                    let r = opened[sy](sys_run[sy](op_openat(&fd, array_view(&f), 1, 0o644)));
                    sys_run[sy](op_close(fd));
                    r
                },
                Err(e) => 0
            };
            check(through, 20, "through a file: ENOTDIR");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&empty), 1, 0o644))), 2, "empty: ENOENT");
            check(opened[sy](sys_run[sy](op_openat(&d, array_view(&nul), 1, 0o644))), 22, "NUL: EINVAL");
            let removed = match sys_run[sy](op_removeat(&d, array_view(&up))) { Ok(u) => 0, Err(e) => e };
            check(removed, 22, "remove ..: EINVAL");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}

//| // surface A-fs-beneath-sim
//| // A path resolves beneath its directory: `/f` and `../f` fail `EXDEV`, `d/../f` opens `f`.
//| fn opened(r: Result<Fd, Int>) -> Int with Sys {
//|     match r {
//|         Ok(fd) => {
//|             sys_run(op_close(fd));
//|             0
//|         },
//|         Err(e) => e,
//|     }
//| }
//|
//| fn check(got: Int, want: Int, ok: Str) {
//|     if got == want { event(ok) } else { event("wrong") }
//| }
//|
//| fn main() -> Int with Sys, Panic {
//|     let f = [0u8; 1];
//|     f.put_str(0, "f");
//|     let dn = [0u8; 1];
//|     dn.put_str(0, "d");
//|     let inside = [0u8; 6];
//|     inside.put_str(0, "d/../f");
//|     let abs = [0u8; 2];
//|     abs.put_str(0, "/f");
//|     let above = [0u8; 4];
//|     above.put_str(0, "../f");
//|     let empty = [0u8; 0];
//|     let nul = [0u8; 2];
//|     nul.put_str(0, "f");
//|     let up = [0u8; 2];
//|     up.put_str(0, "..");
//|     match sys_run(op_cwd()) {
//|         Ok(d) => {
//|             let made = match sys_run(op_mkdirat(&d, &dn, 0o755)) {
//|                 Ok(u) => 0,
//|                 Err(e) => e,
//|             };
//|             let created = opened(sys_run(op_openat(&d, &f, 6, 0o644)));
//|             check(made +% created +% opened(sys_run(op_openat(&d, &inside, 1, 0o644))), 0, "inside");
//|             check(opened(sys_run(op_openat(&d, &abs, 1, 0o644))), 18, "absolute: EXDEV");
//|             check(opened(sys_run(op_openat(&d, &above, 1, 0o644))), 18, "above: EXDEV");
//|             let through = match sys_run(op_openat(&d, &f, 1, 0o644)) {
//|                 Ok(fd) => {
//|                     let r = opened(sys_run(op_openat(&fd, &f, 1, 0o644)));
//|                     sys_run(op_close(fd));
//|                     r
//|                 },
//|                 Err(e) => 0,
//|             };
//|             check(through, 20, "through a file: ENOTDIR");
//|             check(opened(sys_run(op_openat(&d, &empty, 1, 0o644))), 2, "empty: ENOENT");
//|             check(opened(sys_run(op_openat(&d, &nul, 1, 0o644))), 22, "NUL: EINVAL");
//|             let removed = match sys_run(op_removeat(&d, &up)) {
//|                 Ok(u) => 0,
//|                 Err(e) => e,
//|             };
//|             check(removed, 22, "remove ..: EINVAL");
//|             sys_run(op_close(d));
//|             0
//|         },
//|         Err(e) => e,
//|     }
//| }
