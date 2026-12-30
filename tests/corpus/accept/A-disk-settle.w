// corpus.md §5.R.8 A-disk-settle ✅ R-Device clause 13 on the root's `Loopback` tree: a write is unsynced until `op_sync` or a syncing close; `disk_unsynced[lb](-1)` answers in how many ways a crash can leave the first file holding such writes, and `disk_settle[lb](-1, how)` leaves it as a crash would, lost, kept, or torn three ways (the last write cut to its first half, missing its first half, or missing its second half with the file as long as if written, a missing byte zero past the old end); `disk_lose[lb](f, 0)` leaves the writes readable but never durable, a later sync succeeding without them and any crash taking them back, and `disk_lose[lb](f, 1)` takes them back now; one path
// The file is created and the directory synced, so its name is durable; it gets `ab` and a sync, then `cdef` (five ways; torn to a prefix: `abcd`), `wxyz` at 4 (torn, its first half missing: `abcd..yz`, the dots zeros), `wxyz` at 8 (torn, its second half missing: `wx..`), `xy` at 12 (lost), `xy` again (kept), `zz` at 14 failing to sync (doomed: still read, one way left, and after `q` at 0 the next sync reports the failure (`Err(5)`, changing nothing) and the one after it succeeds, still unsynced: a crash keeping everything keeps `q` and loses `zz`), `zz` failing to sync and evicted (gone at once), `zz` again and a close of its write descriptor, which syncs: nothing is left to settle, and the file reads `qbcd..yzwx..xyzz`.
// --- shared setup ---
effect Disk {
    tail op waker() -> Waker;
    once op cwd(w: Waker) -> Result<Fd, Int>;
    once op open(w: Waker, dir: &Fd, path: &Slice u8, flags: Int) -> Result<Fd, Int>;
    once op write(w: Waker, f: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    once op read(w: Waker, f: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;
    once op sync(w: Waker, f: &Fd) -> Result<Unit, Int>;
    once op size(w: Waker, f: &Fd) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Tree[lb: Loopback](s: Slots[Unit, once]) for Disk shared strict cross {
    tail waker() { slot_new(self.s) }
    once cwd(w: Waker) cont k { slot_submit[lb](self.s, w, k, op_cwd()) }
    once open(w: Waker, dir: &Fd, path: &Slice u8, flags: Int) cont k { slot_submit[lb](self.s, w, k, op_openat(dir, path, flags, 0o644)) }
    once write(w: Waker, f: &Fd, b: &Slice u8, off: usize) cont k { slot_submit[lb](self.s, w, k, op_write_at(f, b, off)) }
    once read(w: Waker, f: &Fd, b: &mut Slice u8, off: usize) cont k { slot_submit[lb](self.s, w, k, op_read_at(f, b, off)) }
    once sync(w: Waker, f: &Fd) cont k { slot_submit[lb](self.s, w, k, op_sync(f)) }
    once size(w: Waker, f: &Fd) cont k { slot_submit[lb](self.s, w, k, op_size(f)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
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
fn count(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn check(got: Int, want: Int, ok: Str) -> Unit {
    if got == want { event(ok) } else { event("wrong") }
}
// The byte at `i` of `f`, -1 when there is none.
fn at_byte[t: Disk](f: &Fd, i: usize) -> Int {
    let one: Array[1] u8 = array_repeat(0u8, 1);
    match t.read(t.waker(), f, array_view_mut(&mut one), i) {
        Ok(n) => if n == 1usize { match byte_get(array_view(&one), 0) { Some(b) => wrap<u8, Int>(b), None => 0 -% 1 } } else { 0 -% 1 },
        Err(e) => 0 -% 1
    }
}
// --- case ---
//~ OUTCOME value 0
//~ TRACE five ways, torn, abcd, no head, 8 bytes, zero, y, no tail, 12 bytes, w, zero, lost, 12 bytes, kept, 14 bytes, doomed, still read, one way, reported, synced, still unsynced, kept, 14 bytes, q kept, evicted, 14 bytes, closed, none to settle, qbcd..yzwx..xyzz
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let name: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut name), 0, "f");
    let ab: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut ab), 0, "ab");
    let cdef: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut cdef), 0, "cdef");
    let wxyz: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut wxyz), 0, "wxyz");
    let xy: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut xy), 0, "xy");
    let zz: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut zz), 0, "zz");
    let q: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut q), 0, "q");
    let back: Array[16] u8 = array_repeat(0u8, 16);
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                let opened = t.open(t.waker(), &d, array_view(&name), 7) on_abort { t.close(t.waker(), d); () };
                match opened {
                    Ok(f) => {
                        t.sync(t.waker(), &d) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&ab), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.sync(t.waker(), &f) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&cdef), 2usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_unsynced[lb](0 -% 1), 5, "five ways");
                        check(disk_settle[lb](0 -% 1, 2), 0, "torn");
                        check(count(t.size(t.waker(), &f)), 4, "abcd") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&wxyz), 4usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_settle[lb](0 -% 1, 3), 0, "no head");
                        check(count(t.size(t.waker(), &f)), 8, "8 bytes") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(at_byte[t](&f, 4usize), 0, "zero") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(at_byte[t](&f, 6usize), 121, "y") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&wxyz), 8usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_settle[lb](0 -% 1, 4), 0, "no tail");
                        check(count(t.size(t.waker(), &f)), 12, "12 bytes") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(at_byte[t](&f, 8usize), 119, "w") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(at_byte[t](&f, 10usize), 0, "zero") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&xy), 12usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_settle[lb](0 -% 1, 0), 0, "lost");
                        check(count(t.size(t.waker(), &f)), 12, "12 bytes") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&xy), 12usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_settle[lb](0 -% 1, 1), 0, "kept");
                        check(count(t.size(t.waker(), &f)), 14, "14 bytes") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&zz), 14usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&f, 0), 1, "doomed");
                        check(count(t.size(t.waker(), &f)), 16, "still read") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_unsynced[lb](0 -% 1), 1, "one way");
                        t.write(t.waker(), &f, array_view(&q), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        let failed = t.sync(t.waker(), &f) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        match failed { Ok(u) => event("wrong"), Err(e) => check(e, 5, "reported") };
                        let synced = t.sync(t.waker(), &f) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        match synced { Ok(u) => event("synced"), Err(e) => event("wrong") };
                        check(disk_unsynced[lb](0 -% 1), 1, "still unsynced");
                        check(disk_settle[lb](0 -% 1, 1), 0, "kept");
                        check(count(t.size(t.waker(), &f)), 14, "14 bytes") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(at_byte[t](&f, 0usize), 113, "q kept") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&zz), 14usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&f, 1), 1, "evicted");
                        check(count(t.size(t.waker(), &f)), 14, "14 bytes") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&zz), 14usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        match t.close(t.waker(), f) { Ok(u) => event("closed"), Err(e) => event("wrong") };
                        check(disk_settle[lb](0 -% 1, 0), 0, "none to settle");
                        let reread = t.open(t.waker(), &d, array_view(&name), 1) on_abort { t.close(t.waker(), d); () };
                        match reread {
                            Ok(g) => {
                                let n = count(t.read(t.waker(), &g, array_view_mut(&mut back), 0usize)) on_abort { t.close(t.waker(), g); t.close(t.waker(), d); () };
                                let first = match byte_get(array_view(&back), 0) { Some(b) => b == 113u8, None => false };
                                let hole = match byte_get(array_view(&back), 5) { Some(b) => b == 0u8, None => false };
                                let last = match byte_get(array_view(&back), 15) { Some(b) => b == 122u8, None => false };
                                let whole = if n == 16 { if first { if hole { last } else { false } } else { false } } else { false };
                                if whole { event("qbcd..yzwx..xyzz") } else { event("wrong") };
                                t.close(t.waker(), g);
                                atomic_store(&out, 0, SeqCst)
                            },
                            Err(e) => ()
                        }
                    },
                    Err(e) => ()
                };
                t.close(t.waker(), d);
                ()
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
