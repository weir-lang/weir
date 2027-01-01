// corpus.md §5.R.8 A-fs-search-path-sim ✅ R-Path clause 11: `op_find_program` finds in the search path, `bin` of the simulated tree, a program to run, by a link too; a file with no execute bit is `EACCES` (13), a name no directory has `ENOENT` (2), one that is no single component `EINVAL` (22), as is a directory descriptor in the search path's place. The program is not read by its descriptor (`EBADF`, 9), and the search path is no directory (`ENOTDIR`, 20)
// World: the simulated tree, whose programs are scripts (systems.md §28.1).
//~ OUTCOME value 0
//~ TRACE
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn made[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
}
fn put[sy: Sys](d: &Fd, name: &Slice u8, text: &Slice u8, mode: Int) -> Unit {
    match sys_run[sy](op_openat(d, name, 6, mode)) {
        Ok(f) => { sys_run[sy](op_write_at(&f, text, 0usize)); sys_run[sy](op_close(f)); () },
        Err(e) => event("put")
    }
}
fn finds[sy: Sys](path: &Fd, d: &Fd) -> Unit {
    check(made[sy](sys_run[sy](op_find_program(path, b"data"))), 13, "no execute bit");
    check(made[sy](sys_run[sy](op_find_program(path, b"none"))), 2, "no such name");
    check(made[sy](sys_run[sy](op_find_program(path, b"bin/p"))), 22, "a path");
    check(made[sy](sys_run[sy](op_find_program(path, b".."))), 22, "the directory above");
    check(made[sy](sys_run[sy](op_find_program(path, b""))), 22, "no name");
    check(made[sy](sys_run[sy](op_find_program(d, b"p"))), 22, "a directory");
    check(made[sy](sys_run[sy](op_openat(path, b"p", 1, 0))), 20, "a file of the search path");
    check(made[sy](sys_run[sy](op_find_program(path, b"away"))), 0, "a link out of it");
    match sys_run[sy](op_find_program(path, b"p")) {
        Ok(p) => {
            let b: Array[4] u8 = array_repeat(0u8, 4);
            check(match sys_run[sy](op_read_at(&p, array_view_mut(&mut b), 0usize)) { Ok(n) => 0, Err(e) => e }, 9, "read");
            check(match sys_run[sy](op_get_option(&p, 1)) { Ok(v) => 0, Err(e) => e }, 9, "an option");
            check(match sys_run[sy](op_send_to(&p, b"x", b"\x04\x00\x01\x00\x7f\x00\x00\x01", 9223372036854775807)) { Ok(n) => 0, Err(e) => e }, 9, "a datagram");
            check(made[sy](sys_run[sy](op_spawn(&p, d, b"\x00\x01\x01\x01\x01\x00\x00\x00\x00\x00\x00\x00p\x00"))), 0, "run");
            sys_run[sy](op_close(p));
            ()
        },
        Err(e) => event("no program")
    }
}
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            sys_run[sy](op_mkdirat(&d, b"bin", 493));
            put[sy](&d, b"bin/p", b"#!sim\n", 73);
            put[sy](&d, b"bin/data", b"#!sim\n", 420);
            put[sy](&d, b"q", b"#!sim\n", 493);
            sys_run[sy](op_symlinkat(&d, b"../q", b"bin/away"));
            match sys_run[sy](op_search_path()) {
                Ok(path) => { finds[sy](&path, &d); sys_run[sy](op_close(path)); () },
                Err(e) => event("no search path")
            };
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
