// corpus.md §5.R.8 A-fs-metadata-sim ✅ R-Path: `op_statat` and `op_fstat` write the 128-byte metadata record of systems.md §27.3 on the simulated tree: a file, a directory and a link (not followed, and followed to the file), with the inode numbers made in order, modes, link counts, sizes and blocks. `ERANGE` on 127 bytes, `EINVAL` for a `follow` other than 0 or 1, and a write after `op_timeout(5)` moves the file's modification time 5 ns past the epoch but not its birth
// The access time stays at birth through writes, as on a `noatime` mount. A removal or rename stamps the node's change time and not its modification time, and an open file or directory whose name was removed counts no link, as Linux's do. World: the simulated tree, whose root is inode 1 and whose wall clock starts at 1 000 000 000 s (systems.md §27.5). Offsets: mode at 4, nlink 8, ino 24, size 32, blocks 40, access nanoseconds 72, modification seconds 80 and nanoseconds 88, change nanoseconds 104, birth nanoseconds 120.
//~ OUTCOME value 0
//~ TRACE made d f l, stat f: 128, file: mode 0100644 inode 3 size 3 one block, mtime at the epoch, root: two links and one for d, d: mode 040755 inode 2, l: mode 0120777 inode 4 size 1, l followed: inode 3, short: ERANGE, follow 2: EINVAL, file slash: ENOTDIR, fstat f: inode 3, written at 5 ns, born at the epoch, an empty write stamps nothing, accessed at birth, removed while open: no link and changed at 7 ns only, renamed link: changed at 7 ns only, removed directory: no link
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
fn u32_at[p: Panic](b: &Slice u8, at: usize) -> Int {
    from<u32, Int>(load_le<u32>[p](b, at))
}
fn u64_at[p: Panic](b: &Slice u8, at: usize) -> Int {
    wrap<u64, Int>(load_le<u64>[p](b, at))
}
fn main[sy: Sys, p: Panic]() -> Int {
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    let dn: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut dn), 0, "d");
    let ln: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut ln), 0, "l");
    let dot: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut dot), 0, ".");
    let data: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut data), 0, "abc");
    let rec: Array[128] u8 = array_repeat(0u8, 128);
    let short: Array[127] u8 = array_repeat(0u8, 127);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let made = unit(sys_run[sy](op_mkdirat(&d, array_view(&dn), 0o755)));
            match sys_run[sy](op_openat(&d, array_view(&f), 6, 0o644)) {
                Ok(fd) => {
                    let w = sys_run[sy](op_write_at(&fd, array_view(&data), 0usize));
                    sys_run[sy](op_close(fd));
                    ()
                },
                Err(e) => event("wrong")
            };
            let linked = unit(sys_run[sy](op_symlinkat(&d, array_view(&f), array_view(&ln))));
            check(both(made == 0, linked == 0), "made d f l");
            check(count(sys_run[sy](op_statat(&d, array_view(&f), 1, array_view_mut(&mut rec)))) == 128, "stat f: 128");
            check(both(both(u32_at[p](array_view(&rec), 4usize) == 33188, u64_at[p](array_view(&rec), 24usize) == 3), both(u64_at[p](array_view(&rec), 32usize) == 3, u64_at[p](array_view(&rec), 40usize) == 1)), "file: mode 0100644 inode 3 size 3 one block");
            check(both(u64_at[p](array_view(&rec), 80usize) == 1000000000, u32_at[p](array_view(&rec), 88usize) == 0), "mtime at the epoch");
            let r = count(sys_run[sy](op_statat(&d, array_view(&dot), 0, array_view_mut(&mut rec))));
            check(both(r == 128, both(u32_at[p](array_view(&rec), 8usize) == 3, u64_at[p](array_view(&rec), 24usize) == 1)), "root: two links and one for d");
            let r = count(sys_run[sy](op_statat(&d, array_view(&dn), 0, array_view_mut(&mut rec))));
            check(both(r == 128, both(u32_at[p](array_view(&rec), 4usize) == 16877, u64_at[p](array_view(&rec), 24usize) == 2)), "d: mode 040755 inode 2");
            let r = count(sys_run[sy](op_statat(&d, array_view(&ln), 0, array_view_mut(&mut rec))));
            check(both(both(r == 128, u32_at[p](array_view(&rec), 4usize) == 41471), both(u64_at[p](array_view(&rec), 24usize) == 4, u64_at[p](array_view(&rec), 32usize) == 1)), "l: mode 0120777 inode 4 size 1");
            let r = count(sys_run[sy](op_statat(&d, array_view(&ln), 1, array_view_mut(&mut rec))));
            check(both(r == 128, u64_at[p](array_view(&rec), 24usize) == 3), "l followed: inode 3");
            check(count(sys_run[sy](op_statat(&d, array_view(&f), 1, array_view_mut(&mut short)))) == 0 -% 34, "short: ERANGE");
            check(count(sys_run[sy](op_statat(&d, array_view(&f), 2, array_view_mut(&mut rec)))) == 0 -% 22, "follow 2: EINVAL");
            let fslash: Array[2] u8 = array_repeat(0u8, 2);
            put_str[p](array_view_mut(&mut fslash), 0, "f/");
            check(count(sys_run[sy](op_statat(&d, array_view(&fslash), 0, array_view_mut(&mut rec)))) == 0 -% 20, "file slash: ENOTDIR");
            sys_run[sy](op_timeout(5));
            match sys_run[sy](op_openat(&d, array_view(&f), 2, 0o644)) {
                Ok(fd) => {
                    let w = sys_run[sy](op_write_at(&fd, array_view(&data), 1usize));
                    let r = count(sys_run[sy](op_fstat(&fd, array_view_mut(&mut rec))));
                    check(both(r == 128, u64_at[p](array_view(&rec), 24usize) == 3), "fstat f: inode 3");
                    check(both(u64_at[p](array_view(&rec), 80usize) == 1000000000, u32_at[p](array_view(&rec), 88usize) == 5), "written at 5 ns");
                    check(u32_at[p](array_view(&rec), 120usize) == 0, "born at the epoch");
                    sys_run[sy](op_timeout(2));
                    let none: Array[0] u8 = array_repeat(0u8, 0);
                    let z = sys_run[sy](op_write_at(&fd, array_view(&none), 0usize));
                    let r = count(sys_run[sy](op_fstat(&fd, array_view_mut(&mut rec))));
                    check(both(r == 128, u32_at[p](array_view(&rec), 88usize) == 5), "an empty write stamps nothing");
                    check(u32_at[p](array_view(&rec), 72usize) == 0, "accessed at birth");
                    let rm = unit(sys_run[sy](op_removeat(&d, array_view(&f))));
                    let r = count(sys_run[sy](op_fstat(&fd, array_view_mut(&mut rec))));
                    check(both(both(rm +% r == 128, u32_at[p](array_view(&rec), 8usize) == 0), both(u32_at[p](array_view(&rec), 104usize) == 7, u32_at[p](array_view(&rec), 88usize) == 5)), "removed while open: no link and changed at 7 ns only");
                    sys_run[sy](op_close(fd));
                    ()
                },
                Err(e) => event("wrong")
            };
            let mn: Array[1] u8 = array_repeat(0u8, 1);
            put_str[p](array_view_mut(&mut mn), 0, "m");
            let rn = unit(sys_run[sy](op_renameat(&d, array_view(&ln), array_view(&mn), 0)));
            let r = count(sys_run[sy](op_statat(&d, array_view(&mn), 0, array_view_mut(&mut rec))));
            check(both(rn +% r == 128, both(u32_at[p](array_view(&rec), 104usize) == 7, u32_at[p](array_view(&rec), 88usize) == 0)), "renamed link: changed at 7 ns only");
            match sys_run[sy](op_openat(&d, array_view(&dn), 33, 0o644)) {
                Ok(dd) => {
                    let rm = unit(sys_run[sy](op_removeat(&d, array_view(&dn))));
                    let r = count(sys_run[sy](op_fstat(&dd, array_view_mut(&mut rec))));
                    check(both(rm +% r == 128, u32_at[p](array_view(&rec), 8usize) == 0), "removed directory: no link");
                    sys_run[sy](op_close(dd));
                    ()
                },
                Err(e) => event("wrong")
            };
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
