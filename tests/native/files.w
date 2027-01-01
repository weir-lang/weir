// Decisions 4130-4137: every file-system device op (R-Path), through a completion executor
// (`slot_submit`, so the real backends run them on their file pool) and through `sys_run` (a
// blocking call), beneath the working directory: the simulated tree's root, or the empty
// directory the test runs the binary in. A check that fails names itself in the trace; every op
// and errno is the same on the interpreter's simulated world, the native simulator, io_uring and
// epoll. Then the `Loopback` device's tree, the simulated one on every backend, holds none of
// what the first part made. `main` returns the bytes read back, the names listed and the sizes.
effect Fs {
    once op cwd() -> Result<Fd, Int>;
    once op open(d: &Fd, path: &Slice u8, flags: Int) -> Result<Fd, Int>;
    once op mkdir(d: &Fd, path: &Slice u8) -> Result<Unit, Int>;
    once op remove(d: &Fd, path: &Slice u8) -> Result<Unit, Int>;
    once op rename(d: &Fd, from: &Slice u8, to: &Slice u8) -> Result<Unit, Int>;
    once op size(f: &Fd) -> Result<usize, Int>;
    once op list(d: &Fd, b: &mut Slice u8, at: usize) -> Result<usize, Int>;
    once op read_at(f: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;
    once op write_at(f: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    linear op close(f: Fd) -> Result<Unit, Int>;
}
handler Files[rx: Reactor](s: Slots[Unit, once]) for Fs shared cross {
    once cwd() cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_cwd()); () }
    once open(d: &Fd, path: &Slice u8, flags: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_openat(d, path, flags, 0o644)); () }
    once mkdir(d: &Fd, path: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_mkdirat(d, path, 0o755)); () }
    once remove(d: &Fd, path: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_removeat(d, path)); () }
    once rename(d: &Fd, from: &Slice u8, to: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_renameat(d, from, to, 0)); () }
    once size(f: &Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_size(f)); () }
    once list(d: &Fd, b: &mut Slice u8, at: usize) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_list(d, b, at)); () }
    once read_at(f: &Fd, b: &mut Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_read_at(f, b, off)); () }
    once write_at(f: &Fd, b: &Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_write_at(f, b, off)); () }
    linear close(f: Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_close(f)); () }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[rx](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// The same ops on the root's `Loopback`: the simulated tree whatever the device.
handler MemFiles[lb: Loopback](s: Slots[Unit, once]) for Fs shared cross {
    once cwd() cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_cwd()); () }
    once open(d: &Fd, path: &Slice u8, flags: Int) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_openat(d, path, flags, 0o644)); () }
    once mkdir(d: &Fd, path: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_mkdirat(d, path, 0o755)); () }
    once remove(d: &Fd, path: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_removeat(d, path)); () }
    once rename(d: &Fd, from: &Slice u8, to: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_renameat(d, from, to, 0)); () }
    once size(f: &Fd) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_size(f)); () }
    once list(d: &Fd, b: &mut Slice u8, at: usize) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_list(d, b, at)); () }
    once read_at(f: &Fd, b: &mut Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_read_at(f, b, off)); () }
    once write_at(f: &Fd, b: &Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_write_at(f, b, off)); () }
    linear close(f: Fd) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_close(f)); () }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[lb](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// Flags (decision 4131).
fn READ() -> Int { 1 }
fn WRITE() -> Int { 2 }
fn CREATE() -> Int { 4 }
fn TRUNC() -> Int { 8 }
fn EXCL() -> Int { 16 }
fn DIR() -> Int { 32 }
// `s` into `b`, its length.
fn put[p: Panic](b: &mut Array[32] u8, s: Str) -> usize { put_str[p](array_view_mut(b), 0usize, s) }
fn check(what: Str, got: Int, want: Int) -> Unit {
    if got == want { () } else { event(what) }
}
// A result's errno, 0 for a success.
fn unit_code(r: Result<Unit, Int>) -> Int { match r { Ok(u) => 0, Err(e) => e } }
fn count_code(r: Result<usize, Int>) -> Int { match r { Ok(n) => 0, Err(e) => e } }
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
// Opens `path` beneath `d` with `flags` expecting `errno`; a descriptor it made after all is closed.
fn open_fails[fs: Fs, p: Panic](d: &Fd, pb: &mut Array[32] u8, path: Str, flags: Int, errno: Int) -> Unit {
    let n = put[p](pb, path);
    match fs.open(d, slice[p](array_view(&*pb), 0usize, n), flags) {
        Ok(f) => { fs.close(f); event(path) },
        Err(e) => check(path, e, errno)
    }
}
fn mkdir_code[fs: Fs, p: Panic](d: &Fd, pb: &mut Array[32] u8, path: Str) -> Int {
    let n = put[p](pb, path);
    unit_code(fs.mkdir(d, slice[p](array_view(&*pb), 0usize, n)))
}
fn remove_code[fs: Fs, p: Panic](d: &Fd, pb: &mut Array[32] u8, path: Str) -> Int {
    let n = put[p](pb, path);
    unit_code(fs.remove(d, slice[p](array_view(&*pb), 0usize, n)))
}
fn rename_code[fs: Fs, p: Panic](d: &Fd, pb: &mut Array[32] u8, qb: &mut Array[32] u8, from: Str, to: Str) -> Int {
    let n = put[p](pb, from);
    let m = put[p](qb, to);
    unit_code(fs.rename(d, slice[p](array_view(&*pb), 0usize, n), slice[p](array_view(&*qb), 0usize, m)))
}
// The file part, beneath `d`: what it read and listed, as one number.
fn tree[fs: Fs, sy: Sys, p: Panic](d: &Fd) -> Int {
    let pb: Array[32] u8 = array_repeat(0u8, 32);
    let qb: Array[32] u8 = array_repeat(0u8, 32);
    let names: Array[16] u8 = array_repeat(0u8, 16);
    let hello: Array[5] u8 = array_repeat(0u8, 5);
    let hn = put_str[p](array_view_mut(&mut hello), 0usize, "hello");
    let back: Array[8] u8 = array_repeat(0u8, 8);
    let total = 0;
    check("mkdir a", mkdir_code[fs, p](d, &mut pb, "a"), 0);
    check("mkdir a again", mkdir_code[fs, p](d, &mut pb, "a"), 17);
    check("mkdir x/y", mkdir_code[fs, p](d, &mut pb, "x/y"), 2);
    check("mkdir a/..", mkdir_code[fs, p](d, &mut pb, "a/.."), 22);
    check("mkdir /a", mkdir_code[fs, p](d, &mut pb, "/a"), 18);
    open_fails[fs, p](d, &mut pb, "", READ(), 2);
    open_fails[fs, p](d, &mut pb, "/etc/passwd", READ(), 18);
    open_fails[fs, p](d, &mut pb, "..", READ(), 18);
    open_fails[fs, p](d, &mut pb, "a/../..", DIR(), 18);
    open_fails[fs, p](d, &mut pb, "nope", READ(), 2);
    open_fails[fs, p](d, &mut pb, "a", WRITE(), 21);
    open_fails[fs, p](d, &mut pb, "a/g/", READ() +% WRITE() +% CREATE(), 21);
    open_fails[fs, p](d, &mut pb, "a/f", 0, 22);
    open_fails[fs, p](d, &mut pb, "a/f", 64, 22);
    open_fails[fs, p](d, &mut pb, "a/f", READ() +% CREATE(), 22);
    open_fails[fs, p](d, &mut pb, "a/f", DIR() +% WRITE(), 22);
    open_fails[fs, p](d, &mut pb, "a/f", READ() +% EXCL(), 22);
    let n = put[p](&mut pb, "a/f");
    match fs.open(d, slice[p](array_view(&pb), 0usize, n), READ() +% WRITE() +% CREATE() +% TRUNC()) {
        Ok(f) => {
            check("write_at", count(fs.write_at(&f, array_view(&hello), 0usize) on_abort { fs.close(f); () }), 5);
            check("size", count(fs.size(&f) on_abort { fs.close(f); () }), 5);
            check("read_at", count(fs.read_at(&f, array_view_mut(&mut back), 1usize) on_abort { fs.close(f); () }), 4);
            total = total +% match byte_get(array_view(&back), 0usize) { Some(b) => from<u8, Int>(b), None => 0 };
            open_fails[fs, p](d, &mut pb, "a/f", READ() +% WRITE() +% CREATE() +% EXCL(), 17) on_abort { fs.close(f); () };
            open_fails[fs, p](d, &mut pb, "a/f", DIR(), 20) on_abort { fs.close(f); () };
            open_fails[fs, p](d, &mut pb, "a/f/", READ(), 20) on_abort { fs.close(f); () };
            // Read-only and write-only descriptors.
            let rn = put[p](&mut pb, "a/f") on_abort { fs.close(f); () };
            let ro = fs.open(d, slice[p](array_view(&pb), 0usize, rn), READ()) on_abort { fs.close(f); () };
            match ro {
                Ok(r) => {
                    check("write_at read-only", count_code(fs.write_at(&r, array_view(&hello), 0usize) on_abort { fs.close(r); fs.close(f); () }), 9);
                    check("size read-only", count(fs.size(&r) on_abort { fs.close(r); fs.close(f); () }), 5);
                    check("close read-only", unit_code(fs.close(r) on_abort { fs.close(f); () }), 0)
                },
                Err(e) => event("open read-only")
            };
            let wo = fs.open(d, slice[p](array_view(&pb), 0usize, rn), WRITE()) on_abort { fs.close(f); () };
            match wo {
                Ok(w) => {
                    check("read_at write-only", count_code(fs.read_at(&w, array_view_mut(&mut back), 0usize) on_abort { fs.close(w); fs.close(f); () }), 9);
                    check("close write-only", unit_code(fs.close(w) on_abort { fs.close(f); () }), 0)
                },
                Err(e) => event("open write-only")
            };
            // A directory opened READ is a directory descriptor.
            let an = put[p](&mut pb, "a") on_abort { fs.close(f); () };
            let dir = fs.open(d, slice[p](array_view(&pb), 0usize, an), READ()) on_abort { fs.close(f); () };
            match dir {
                Ok(a) => {
                    check("read_at a directory", count_code(fs.read_at(&a, array_view_mut(&mut back), 0usize) on_abort { fs.close(a); fs.close(f); () }), 21);
                    check("write_at a directory", count_code(fs.write_at(&a, array_view(&hello), 0usize) on_abort { fs.close(a); fs.close(f); () }), 9);
                    check("size of a directory", count_code(fs.size(&a) on_abort { fs.close(a); fs.close(f); () }), 21);
                    check("list a", count(fs.list(&a, array_view_mut(&mut names), 0usize) on_abort { fs.close(a); fs.close(f); () }), 1);
                    total = total +% match byte_get(array_view(&names), 1usize) { Some(b) => from<u8, Int>(b), None => 0 };
                    fs.close(a); ()
                },
                Err(e) => event("open a")
            };
            check("list a file", count_code(fs.list(&f, array_view_mut(&mut names), 0usize) on_abort { fs.close(f); () }), 20);
            check("rename a/f b", rename_code[fs, p](d, &mut pb, &mut qb, "a/f", "b") on_abort { fs.close(f); () }, 0);
            check("list .", count(fs.list(d, array_view_mut(&mut names), 0usize) on_abort { fs.close(f); () }), 2);
            check("list from 1", count(fs.list(d, slice_mut[p](array_view_mut(&mut names), 0usize, 3usize), 1usize) on_abort { fs.close(f); () }), 1);
            check("list too short", count_code(fs.list(d, slice_mut[p](array_view_mut(&mut names), 0usize, 1usize), 1usize) on_abort { fs.close(f); () }), 34);
            check("list past the end", count(fs.list(d, array_view_mut(&mut names), 5usize) on_abort { fs.close(f); () }), 0);
            check("rename a a/c", rename_code[fs, p](d, &mut pb, &mut qb, "a", "a/c") on_abort { fs.close(f); () }, 22);
            check("rename b a", rename_code[fs, p](d, &mut pb, &mut qb, "b", "a") on_abort { fs.close(f); () }, 21);
            check("mkdir e", mkdir_code[fs, p](d, &mut pb, "e") on_abort { fs.close(f); () }, 0);
            check("rename a e", rename_code[fs, p](d, &mut pb, &mut qb, "a", "e") on_abort { fs.close(f); () }, 0);
            check("rename e b", rename_code[fs, p](d, &mut pb, &mut qb, "e", "b") on_abort { fs.close(f); () }, 20);
            check("rename b/ c", rename_code[fs, p](d, &mut pb, &mut qb, "b/", "c") on_abort { fs.close(f); () }, 20);
            check("remove e", remove_code[fs, p](d, &mut pb, "e") on_abort { fs.close(f); () }, 0);
            check("remove e again", remove_code[fs, p](d, &mut pb, "e") on_abort { fs.close(f); () }, 2);
            check("mkdir g", mkdir_code[fs, p](d, &mut pb, "g") on_abort { fs.close(f); () }, 0);
            check("mkdir g/h", mkdir_code[fs, p](d, &mut pb, "g/h") on_abort { fs.close(f); () }, 0);
            check("remove g", remove_code[fs, p](d, &mut pb, "g") on_abort { fs.close(f); () }, 39);
            check("remove g/h/", remove_code[fs, p](d, &mut pb, "g/h/") on_abort { fs.close(f); () }, 0);
            check("remove .", remove_code[fs, p](d, &mut pb, ".") on_abort { fs.close(f); () }, 22);
            // Blocking calls, with two path operands.
            let sn = put[p](&mut pb, "g") on_abort { fs.close(f); () };
            let tn = put[p](&mut qb, "t") on_abort { fs.close(f); () };
            check("sys_run rename g t", unit_code(sys_run[sy](op_renameat(d, slice[p](array_view(&pb), 0usize, sn), slice[p](array_view(&qb), 0usize, tn), 0))), 0);
            check("sys_run remove t", unit_code(sys_run[sy](op_removeat(d, slice[p](array_view(&qb), 0usize, tn)))), 0);
            check("sys_run remove t again", unit_code(sys_run[sy](op_removeat(d, slice[p](array_view(&qb), 0usize, tn)))), 2);
            // A removed file stays readable through a descriptor opened before.
            check("remove b", remove_code[fs, p](d, &mut pb, "b") on_abort { fs.close(f); () }, 0);
            check("size removed", count(fs.size(&f) on_abort { fs.close(f); () }), 5);
            total = total *% 100 +% count(fs.read_at(&f, array_view_mut(&mut back), 0usize) on_abort { fs.close(f); () });
            check("close", unit_code(fs.close(f)), 0)
        },
        Err(e) => event("open a/f")
    };
    check("list empty", count(fs.list(d, array_view_mut(&mut names), 0usize)), 0);
    total
}
fn main[rx: Reactor, lb: Loopback, sy: Sys, al: Alloc, p: Panic]() -> Int {
    let total = 0;
    with fs = Files[rx](slots[al]()) {
        match fs.cwd() {
            Ok(d) => {
                total = tree[fs, sy, p](&d) on_abort { fs.close(d); () };
                fs.close(d); ()
            },
            Err(e) => event("cwd")
        }
    };
    with mem = MemFiles[lb](slots[al]()) {
        match mem.cwd() {
            Ok(d) => {
                let names: Array[16] u8 = array_repeat(0u8, 16);
                let pb: Array[32] u8 = array_repeat(0u8, 32);
                check("loopback list", count(mem.list(&d, array_view_mut(&mut names), 0usize) on_abort { mem.close(d); () }), 0);
                check("loopback mkdir m", mkdir_code[mem, p](&d, &mut pb, "m") on_abort { mem.close(d); () }, 0);
                check("loopback list m", count(mem.list(&d, array_view_mut(&mut names), 0usize) on_abort { mem.close(d); () }), 1);
                check("loopback remove m", remove_code[mem, p](&d, &mut pb, "m") on_abort { mem.close(d); () }, 0);
                mem.close(d); ()
            },
            Err(e) => event("loopback cwd")
        }
    };
    total
}
