// Systems.md §27.3, §27.4 on every device (`metadata_real_backends`): `op_statat`, `op_fstat`,
// `op_readlinkat` and `op_symlinkat` beneath the working directory, checking only what Linux
// answers alike on every file system and the simulated tree answers too: the type bits, the
// owner's permission bits (a mode under any umask), a link's whole mode, a file's size and link
// count, one inode number through a link and through a descriptor, each errno, and a
// modification time within ten seconds of the wall clock. Each check names itself in the trace,
// a failed one as `wrong`; the run leaves the directory empty.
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
fn u32_at[p: Panic](b: &Bytes, at: usize) -> Int {
    from<u32, Int>(load_le<u32>[p](b, at))
}
fn u64_at[p: Panic](b: &Bytes, at: usize) -> Int {
    wrap<u64, Int>(load_le<u64>[p](b, at))
}
// The type bits and the owner's permission bits of the record in `st`.
fn kind_owner[p: Panic](st: &Bytes) -> Int {
    bit_and(u32_at[p](st, 4usize), 61888)
}
fn stat[sy: Sys, p: Panic](d: &Fd, pb: &mut Bytes[8], path: Str, follow: Int, st: &mut Bytes) -> Int {
    let n = put_str[p](pb, 0usize, path);
    count(sys_run[sy](op_statat(d, slice[p](pb, 0usize, n), follow, st)))
}
fn link[sy: Sys, p: Panic](d: &Fd, pb: &mut Bytes[8], qb: &mut Bytes[8], target: Str, path: Str) -> Int {
    let n = put_str[p](pb, 0usize, target);
    let m = put_str[p](qb, 0usize, path);
    unit(sys_run[sy](op_symlinkat(d, slice[p](pb, 0usize, n), slice[p](qb, 0usize, m))))
}
fn readlink[sy: Sys, p: Panic](d: &Fd, pb: &mut Bytes[8], path: Str, b: &mut Bytes) -> Int {
    let n = put_str[p](pb, 0usize, path);
    count(sys_run[sy](op_readlinkat(d, slice[p](pb, 0usize, n), b)))
}
fn remove[sy: Sys, p: Panic](d: &Fd, pb: &mut Bytes[8], path: Str) -> Int {
    let n = put_str[p](pb, 0usize, path);
    unit(sys_run[sy](op_removeat(d, slice[p](pb, 0usize, n))))
}
fn main[sy: Sys, p: Panic]() -> Int {
    let st: Bytes[128] = bytes_new(128);
    let short: Bytes[127] = bytes_new(127);
    let pb: Bytes[8] = bytes_new(8);
    let qb: Bytes[8] = bytes_new(8);
    let back: Bytes[8] = bytes_new(8);
    let one: Bytes[1] = bytes_new(1);
    let data: Bytes[3] = bytes_new(3);
    put_str[p](&mut data, 0usize, "abc");
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let n = put_str[p](&mut pb, 0usize, "f");
            let ino = match sys_run[sy](op_openat(&d, slice[p](&pb, 0usize, n), 6)) {
                Ok(f) => {
                    let w = sys_run[sy](op_write_at(&f, &data, 0usize));
                    check(count(sys_run[sy](op_fstat(&f, &mut st))) == 128, "fstat f: 128");
                    let i = u64_at[p](&st, 24usize);
                    sys_run[sy](op_close(f));
                    i
                },
                Err(e) => 0
            };
            check(kind_owner[p](&st) == 33152, "file: type 8, owner rw");
            check(both(u64_at[p](&st, 32usize) == 3, u32_at[p](&st, 8usize) == 1), "size 3, one link");
            let late = u64_at[p](&st, 80usize) *% 1000000000 -% sys_run[sy](op_realtime());
            check(both(late < 10000000000, late > 0 -% 10000000000), "modified now");
            check(count(sys_run[sy](op_fstat(&d, &mut st))) == 128, "fstat the directory");
            check(bit_and(u32_at[p](&st, 4usize), 61440) == 16384, "directory: type 4");
            let m = put_str[p](&mut pb, 0usize, "sub");
            check(unit(sys_run[sy](op_mkdirat(&d, slice[p](&pb, 0usize, m)))) == 0, "mkdir sub");
            check(stat[sy, p](&d, &mut pb, "sub", 1, &mut st) == 128, "stat sub");
            check(kind_owner[p](&st) == 16832, "sub: type 4, owner rwx");
            check(link[sy, p](&d, &mut pb, &mut qb, "f", "l") == 0, "link l to f");
            check(stat[sy, p](&d, &mut pb, "l", 0, &mut st) == 128, "stat l");
            check(both(u32_at[p](&st, 4usize) == 41471, u64_at[p](&st, 32usize) == 1), "l: mode 0120777, size 1");
            check(stat[sy, p](&d, &mut pb, "l", 1, &mut st) == 128, "stat l followed");
            check(both(u64_at[p](&st, 24usize) == ino, u64_at[p](&st, 32usize) == 3), "l followed: f's inode");
            check(readlink[sy, p](&d, &mut pb, "l", &mut back) == 1, "read l: 1");
            check(match byte_get(&back, 0usize) { Some(b) => b == 102u8, None => false }, "read l: f");
            check(readlink[sy, p](&d, &mut pb, "l", &mut one) == 0 -% 34, "no spare byte: ERANGE");
            check(readlink[sy, p](&d, &mut pb, "f", &mut back) == 0 -% 22, "a file: EINVAL");
            check(readlink[sy, p](&d, &mut pb, "sub", &mut back) == 0 -% 22, "a directory: EINVAL");
            check(readlink[sy, p](&d, &mut pb, "l/", &mut back) == 0 -% 20, "l slash: ENOTDIR");
            check(readlink[sy, p](&d, &mut pb, "none", &mut back) == 0 -% 2, "missing: ENOENT");
            check(link[sy, p](&d, &mut pb, &mut qb, "f", "l") == 17, "taken: EEXIST");
            check(link[sy, p](&d, &mut pb, &mut qb, "/f", "abs") == 18, "absolute: EXDEV");
            check(link[sy, p](&d, &mut pb, &mut qb, "../x", "out") == 0, "link out");
            check(stat[sy, p](&d, &mut pb, "out", 1, &mut st) == 0 -% 18, "out followed: EXDEV");
            check(stat[sy, p](&d, &mut pb, "out", 0, &mut st) == 128, "out not followed");
            check(link[sy, p](&d, &mut pb, &mut qb, "nothing", "gone") == 0, "link gone");
            check(stat[sy, p](&d, &mut pb, "gone", 1, &mut st) == 0 -% 2, "dangling: ENOENT");
            check(stat[sy, p](&d, &mut pb, "gone", 0, &mut st) == 128, "dangling not followed");
            check(link[sy, p](&d, &mut pb, &mut qb, "loop", "loop") == 0, "link loop");
            check(stat[sy, p](&d, &mut pb, "loop", 1, &mut st) == 0 -% 40, "loop: ELOOP");
            check(stat[sy, p](&d, &mut pb, "f", 2, &mut st) == 0 -% 22, "follow 2: EINVAL");
            check(stat[sy, p](&d, &mut pb, "f", 1, &mut short) == 0 -% 34, "short: ERANGE");
            check(stat[sy, p](&d, &mut pb, "f/", 1, &mut st) == 0 -% 20, "f slash: ENOTDIR");
            let gone = remove[sy, p](&d, &mut pb, "l") +% remove[sy, p](&d, &mut pb, "out")
                +% remove[sy, p](&d, &mut pb, "gone") +% remove[sy, p](&d, &mut pb, "loop")
                +% remove[sy, p](&d, &mut pb, "f") +% remove[sy, p](&d, &mut pb, "sub");
            check(gone == 0, "removed");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
