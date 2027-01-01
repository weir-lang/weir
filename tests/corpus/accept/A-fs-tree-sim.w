// corpus.md §5.R.8 A-fs-tree-sim ✅ R-Path on the simulated tree: a directory made, a file created, written, sized, closed with its error observed, listed in byte order, renamed into the directory, read back there, removed; each errno edge answers as Linux does
// World: the simulated tree, which the corpus and surface harnesses run (the library's default world) and `WEIR_DEVICE=sim weir run` gives the CLI (decision 4186); a bare `weir run` reaches the host's working directory instead.
// The simulated device's tree starts empty at `op_cwd()`'s root. `EEXIST` (17) for a second `mkdir`, `EBADF` (9) for a read of a file opened `WRITE` alone, `ENOTEMPTY` (39) for a directory that holds a file, `ENOENT` (2) for a removed name, `EINVAL` (22) for a flag outside the domain. `op_list` writes the directory `d` then the file `f`, each after its kind byte (4, then 8) and before a NUL byte, and answers 2.
//~ OUTCOME value 0
//~ TRACE mkdir, mkdir again: EEXIST, write, read a write-only file: EBADF, size, close, list: d f, rename into d, remove a non-empty directory: ENOTEMPTY, read back in d, remove d/g, remove d, empty, open a removed file: ENOENT, unknown flag: EINVAL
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
    let dn: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut dn), 0, "d");
    let dg: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut dg), 0, "d/g");
    let data: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut data), 0, "abc");
    let back: Array[3] u8 = array_repeat(0u8, 3);
    let names: Array[8] u8 = array_repeat(0u8, 8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(unit(sys_run[sy](op_mkdirat(&d, array_view(&dn), 0o755))), 0, "mkdir");
            check(unit(sys_run[sy](op_mkdirat(&d, array_view(&dn), 0o755))), 17, "mkdir again: EEXIST");
            let closed = match sys_run[sy](op_openat(&d, array_view(&f), 6, 0o644)) {
                Ok(fd) => {
                    check(count(sys_run[sy](op_write_at(&fd, array_view(&data), 0usize))), 3, "write");
                    let r = sys_run[sy](op_read_at(&fd, array_view_mut(&mut back), 0usize));
                    check(count(r), 0 -% 9, "read a write-only file: EBADF");
                    check(count(sys_run[sy](op_size(&fd))), 3, "size");
                    unit(sys_run[sy](op_close(fd)))
                },
                Err(e) => e
            };
            check(closed, 0, "close");
            let listed = count(sys_run[sy](op_list(&d, array_view_mut(&mut names), 0usize)));
            let order = match byte_get(array_view(&names), 0) { Some(k) => if k == 4u8 { match byte_get(array_view(&names), 1) { Some(b) => b == 100u8, None => false } } else { false }, None => false };
            if order { check(listed, 2, "list: d f") } else { event("wrong") };
            check(unit(sys_run[sy](op_renameat(&d, array_view(&f), array_view(&dg), 0))), 0, "rename into d");
            check(unit(sys_run[sy](op_removeat(&d, array_view(&dn)))), 39, "remove a non-empty directory: ENOTEMPTY");
            let read = match sys_run[sy](op_openat(&d, array_view(&dg), 1, 0o644)) {
                Ok(fd) => {
                    let n = count(sys_run[sy](op_read_at(&fd, array_view_mut(&mut back), 0usize)));
                    sys_run[sy](op_close(fd));
                    n
                },
                Err(e) => 0 -% e
            };
            check(read, 3, "read back in d");
            check(unit(sys_run[sy](op_removeat(&d, array_view(&dg)))), 0, "remove d/g");
            check(unit(sys_run[sy](op_removeat(&d, array_view(&dn)))), 0, "remove d");
            check(count(sys_run[sy](op_list(&d, array_view_mut(&mut names), 0usize))), 0, "empty");
            let gone = match sys_run[sy](op_openat(&d, array_view(&f), 1, 0o644)) {
                Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
                Err(e) => e
            };
            check(gone, 2, "open a removed file: ENOENT");
            let bad = match sys_run[sy](op_openat(&d, array_view(&f), 128, 0o644)) {
                Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
                Err(e) => e
            };
            check(bad, 22, "unknown flag: EINVAL");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}

//| // surface A-fs-tree-sim
//| // The simulated tree from an empty root: make, write, size, close with its error, list, rename,
//| // read back, remove, and each errno edge as Linux answers it.
//| fn unit(r: Result<Unit, Int>) -> Int {
//|     match r {
//|         Ok(u) => 0,
//|         Err(e) => e,
//|     }
//| }
//|
//| fn count(r: Result<usize, Int>) -> Int {
//|     match r {
//|         Ok(n) => n.wrap::<Int>(),
//|         Err(e) => 0 -% e,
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
//|     let dg = [0u8; 3];
//|     dg.put_str(0, "d/g");
//|     let data = [0u8; 3];
//|     data.put_str(0, "abc");
//|     let back = [0u8; 3];
//|     let names = [0u8; 8];
//|     match sys_run(op_cwd()) {
//|         Ok(d) => {
//|             check(unit(sys_run(op_mkdirat(&d, array_view(&dn), 0o755))), 0, "mkdir");
//|             check(unit(sys_run(op_mkdirat(&d, array_view(&dn), 0o755))), 17, "mkdir again: EEXIST");
//|             let closed = match sys_run(op_openat(&d, array_view(&f), 6, 0o644)) {
//|                 Ok(fd) => {
//|                     check(count(sys_run(op_write_at(&fd, array_view(&data), 0usize))), 3, "write");
//|                     let r = sys_run(op_read_at(&fd, array_view_mut(&mut back), 0usize));
//|                     check(count(r), 0 -% 9, "read a write-only file: EBADF");
//|                     check(count(sys_run(op_size(&fd))), 3, "size");
//|                     unit(sys_run(op_close(fd)))
//|                 },
//|                 Err(e) => e,
//|             };
//|             check(closed, 0, "close");
//|             let listed = count(sys_run(op_list(&d, array_view_mut(&mut names), 0usize)));
//|             let order = match names.get(0) {
//|                 Some(k) => k == 4u8 && match names.get(1) {
//|                     Some(b) => b == 100u8,
//|                     None => false,
//|                 },
//|                 None => false,
//|             };
//|             if order { check(listed, 2, "list: d f") } else { event("wrong") };
//|             check(unit(sys_run(op_renameat(&d, array_view(&f), array_view(&dg), RENAME_REPLACE))), 0, "rename into d");
//|             check(
//|                 unit(sys_run(op_removeat(&d, array_view(&dn)))),
//|                 39,
//|                 "remove a non-empty directory: ENOTEMPTY",
//|             );
//|             let read = match sys_run(op_openat(&d, array_view(&dg), 1, 0o644)) {
//|                 Ok(fd) => {
//|                     let n = count(sys_run(op_read_at(&fd, array_view_mut(&mut back), 0usize)));
//|                     sys_run(op_close(fd));
//|                     n
//|                 },
//|                 Err(e) => 0 -% e,
//|             };
//|             check(read, 3, "read back in d");
//|             check(unit(sys_run(op_removeat(&d, array_view(&dg)))), 0, "remove d/g");
//|             check(unit(sys_run(op_removeat(&d, array_view(&dn)))), 0, "remove d");
//|             check(count(sys_run(op_list(&d, array_view_mut(&mut names), 0usize))), 0, "empty");
//|             let gone = match sys_run(op_openat(&d, array_view(&f), 1, 0o644)) {
//|                 Ok(fd) => {
//|                     sys_run(op_close(fd));
//|                     0
//|                 },
//|                 Err(e) => e,
//|             };
//|             check(gone, 2, "open a removed file: ENOENT");
//|             let bad = match sys_run(op_openat(&d, array_view(&f), 128, 0o644)) {
//|                 Ok(fd) => {
//|                     sys_run(op_close(fd));
//|                     0
//|                 },
//|                 Err(e) => e,
//|             };
//|             check(bad, 22, "unknown flag: EINVAL");
//|             sys_run(op_close(d));
//|             0
//|         },
//|         Err(e) => e,
//|     }
//| }
