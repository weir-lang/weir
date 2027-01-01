// corpus.md §5.K.196 A-mut-gate-fs-sim-relink ✅ R-Path, R-Device clause 13: on the simulated tree a file removed with a trailing slash is `ENOTDIR`, a directory renamed onto itself stays linked (a file is made in it), a rename beneath a directory whose creation `disk_lose` took back is `ENOENT` (and the next sync of their parent reports the failure, `EIO`), a removed one-megabyte file taken back four times counts its bytes once each time, and a 16-megabyte one truncated and grown back ten times counts them once
// (kills, as of 84896eb4, `src/interp/files.rs` `898:21` (`sim_remove`), `950:26` (`sim_rename` onto the same node unlinked it), `957:21` (`sim_rename` into an unlinked parent), `671:26` (`set_linked`: the relink subtracted, the memory limit), `834:26` (`sim_open`: a truncation added, the memory limit)) World: the simulated tree.
//~ OUTCOME value 0
//~ TRACE create f, remove file slash: ENOTDIR, mkdir s, dir onto itself, create s/x, mkdir r, create r/a, mkdir r lost, rename in lost dir: ENOENT, z made, lost dir sync reported, remove z, remove z, remove z, remove z, z back 4 times, z truncated and grown back 10 times
fn res[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r {
        Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
        Err(e) => e
    }
}
fn unit(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
fn check(got: Int, want: Int, ok: Str) -> Unit {
    if got == want { event(ok) } else { event("wrong") }
}
// Opens `z` beneath `c` (`flags` 6 creates, 14 truncates too) and writes `one` at `at`, so it grows to `at` + 1 bytes, zeros before; 1 if the byte was written.
fn grow[sy: Sys](c: &Fd, z: &Slice u8, one: &Slice u8, flags: Int, at: usize) -> Int {
    match sys_run[sy](op_openat(c, z, flags, 0o644)) {
        Ok(fd) => {
            let n = match sys_run[sy](op_write_at(&fd, one, at)) { Ok(k) => k == 1usize, Err(e) => false };
            sys_run[sy](op_close(fd));
            if n { 1 } else { 0 }
        },
        Err(x) => 0
    }
}
fn main[sy: Sys, lb: Loopback, p: Panic]() -> Int {
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    let fs: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut fs), 0, "f/");
    let s: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut s), 0, "s");
    let sx: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut sx), 0, "s/x");
    let r: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut r), 0, "r");
    let ra: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut ra), 0, "r/a");
    let a: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut a), 0, "a");
    let b: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut b), 0, "b");
    let z: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut z), 0, "z");
    match sys_run[sy](op_cwd()) {
        Ok(c) => {
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&f), 6, 0o644))), 0, "create f");
            check(unit(sys_run[sy](op_removeat(&c, array_view(&fs)))), 20, "remove file slash: ENOTDIR");
            check(unit(sys_run[sy](op_mkdirat(&c, array_view(&s), 0o755))), 0, "mkdir s");
            check(unit(sys_run[sy](op_renameat(&c, array_view(&s), array_view(&s), 0))), 0, "dir onto itself");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&sx), 6, 0o644))), 0, "create s/x");
            sys_run[sy](op_sync(&c));
            check(unit(sys_run[sy](op_mkdirat(&c, array_view(&r), 0o755))), 0, "mkdir r");
            check(res[sy](sys_run[sy](op_openat(&c, array_view(&ra), 6, 0o644))), 0, "create r/a");
            match sys_run[sy](op_openat(&c, array_view(&r), 33, 0o644)) {
                Ok(rd) => {
                    check(disk_lose[lb](&c, 1), 1, "mkdir r lost");
                    check(unit(sys_run[sy](op_renameat(&rd, array_view(&a), array_view(&b), 0))), 2, "rename in lost dir: ENOENT");
                    sys_run[sy](op_close(rd));
                    ()
                },
                Err(x) => event("wrong")
            };
            let one: Array[1] u8 = array_repeat(0u8, 1);
            check(grow[sy](&c, array_view(&z), array_view(&one), 6, 1048575usize), 1, "z made");
            check(unit(sys_run[sy](op_sync(&c))), 5, "lost dir sync reported");
            sys_run[sy](op_sync(&c));
            let back = 0;
            for i in 0..4 {
                check(unit(sys_run[sy](op_removeat(&c, array_view(&z)))), 0, "remove z");
                back = back +% disk_lose[lb](&c, 1)
            };
            check(back, 4, "z back 4 times");
            let ok = 0;
            for i in 0..10 {
                ok = ok +% grow[sy](&c, array_view(&z), array_view(&one), 14, 16777215usize)
            };
            check(ok, 10, "z truncated and grown back 10 times");
            sys_run[sy](op_close(c));
            0
        },
        Err(e) => e
    }
}
