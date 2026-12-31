// corpus.md §5.R.8 A-disk-names ✅ R-Device clause 13 on the root's `Loopback` tree: a creation, `rename` or `remove` is unsynced until an `op_sync` of its directory; `disk_settle[lb](-1, how)` settles the tree's unsynced names before any file, as one item (lost takes them all back, kept none, torn the last), a removed file's bytes return with its name; `disk_lose[lb](f, 1)` takes back a directory's unsynced names or a file's unsynced writes, as a failed sync whose pages are evicted loses them, and `disk_lose[lb](d, 0)` leaves a directory's unsynced names in place but never durable, so a sync of it leaves them unsynced and any crash takes them back, until a later change of the directory writes it again: they are unsynced as before the failure, and a sync makes them durable; one path
// `a` is made holding `z` (its close syncs the byte) and the root synced; `b` renamed from it and `c` made, torn: `c` gone, `b` there; `b` removed, lost: `b` back with its `z`; `b` renamed to `a`, lost by `disk_lose`: `b` again; `y` written to `b` and lost by `disk_lose`; `x` made and kept; `x` renamed to `c` and doomed by `disk_lose`: `c` still there; the root's sync reports the failure and the next leaves the rename doomed (one way); `y` made, which revives it (three ways), and the root synced: nothing left, `c` and `y` there, `x` gone.
// --- shared setup ---
effect Disk {
    tail op waker() -> Waker;
    once op cwd(w: Waker) -> Result<Fd, Int>;
    once op open(w: Waker, dir: &Fd, path: &Slice u8, flags: Int) -> Result<Fd, Int>;
    once op write(w: Waker, f: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    once op read(w: Waker, f: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;
    once op sync(w: Waker, f: &Fd) -> Result<Unit, Int>;
    once op size(w: Waker, f: &Fd) -> Result<usize, Int>;
    once op rename(w: Waker, dir: &Fd, from: &Slice u8, to: &Slice u8) -> Result<Unit, Int>;
    once op remove(w: Waker, dir: &Fd, path: &Slice u8) -> Result<Unit, Int>;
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
    once rename(w: Waker, dir: &Fd, from: &Slice u8, to: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_renameat(dir, from, to, 0)) }
    once remove(w: Waker, dir: &Fd, path: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_removeat(dir, path)) }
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
fn check(got: Int, want: Int, ok: Str) -> Unit {
    if got == want { event(ok) } else { event("wrong") }
}
// The length of `path` beneath `d`, -1 when it is absent.
fn len[t: Disk](d: &Fd, path: &Slice u8) -> Int {
    match t.open(t.waker(), d, path, 1) {
        Ok(f) => {
            let n = t.size(t.waker(), &f) on_abort { t.close(t.waker(), f); () };
            t.close(t.waker(), f);
            match n { Ok(k) => wrap<usize, Int>(k), Err(e) => 0 -% 1 }
        },
        Err(e) => 0 -% 1
    }
}
// Makes `path` beneath `d` holding `b`, closed, so its bytes are synced.
fn make[t: Disk](d: &Fd, path: &Slice u8, b: &Slice u8) -> Unit {
    match t.open(t.waker(), d, path, 7) {
        Ok(f) => {
            t.write(t.waker(), &f, b, 0usize) on_abort { t.close(t.waker(), f); () };
            t.close(t.waker(), f);
            ()
        },
        Err(e) => event("wrong")
    }
}
// --- case ---
//~ OUTCOME value 0
//~ TRACE made, synced, torn, c gone, b there, lost, z back, lose, b again, y lost, kept, x there, doomed, c still there, reported, synced, one way, revived, both durable, none left, c there, x gone, y there
// A sync's errno, 0 when it succeeds.
fn errno_of(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let a: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut a), 0, "a");
    let b: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut b), 0, "b");
    let c: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut c), 0, "c");
    let x: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut x), 0, "x");
    let y: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut y), 0, "y");
    let z: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut z), 0, "z");
    let back: Array[1] u8 = array_repeat(0u8, 1);
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                make[t](&d, array_view(&a), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 2, "made");
                t.sync(t.waker(), &d) on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 0, "synced");
                t.rename(t.waker(), &d, array_view(&a), array_view(&b)) on_abort { t.close(t.waker(), d); () };
                make[t](&d, array_view(&c), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                check(disk_settle[lb](0 -% 1, 2), 0, "torn");
                check(len[t](&d, array_view(&c)), 0 -% 1, "c gone") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, array_view(&b)), 1, "b there") on_abort { t.close(t.waker(), d); () };
                t.remove(t.waker(), &d, array_view(&b)) on_abort { t.close(t.waker(), d); () };
                check(disk_settle[lb](0 -% 1, 0), 0, "lost");
                let opened = t.open(t.waker(), &d, array_view(&b), 3) on_abort { t.close(t.waker(), d); () };
                match opened {
                    Ok(f) => {
                        let n = t.read(t.waker(), &f, array_view_mut(&mut back), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        let got = match byte_get(array_view(&back), 0) { Some(v) => v == 122u8, None => false };
                        if got { event("z back") } else { event("wrong") };
                        t.rename(t.waker(), &d, array_view(&b), array_view(&a)) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&d, 1), 1, "lose");
                        check(len[t](&d, array_view(&b)), 1, "b again") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&y), 1usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&f, 1), 1, "y lost");
                        t.close(t.waker(), f);
                        ()
                    },
                    Err(e) => event("wrong")
                };
                make[t](&d, array_view(&x), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                check(disk_settle[lb](0 -% 1, 1), 0, "kept");
                check(len[t](&d, array_view(&x)), 1, "x there") on_abort { t.close(t.waker(), d); () };
                t.rename(t.waker(), &d, array_view(&x), array_view(&c)) on_abort { t.close(t.waker(), d); () };
                check(disk_lose[lb](&d, 0), 1, "doomed");
                check(len[t](&d, array_view(&c)), 1, "c still there") on_abort { t.close(t.waker(), d); () };
                check(errno_of(t.sync(t.waker(), &d)), 5, "reported") on_abort { t.close(t.waker(), d); () };
                check(errno_of(t.sync(t.waker(), &d)), 0, "synced") on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 1, "one way");
                make[t](&d, array_view(&y), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 3, "revived");
                check(errno_of(t.sync(t.waker(), &d)), 0, "both durable") on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 0, "none left");
                check(len[t](&d, array_view(&c)), 1, "c there") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, array_view(&x)), 0 -% 1, "x gone") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, array_view(&y)), 1, "y there") on_abort { t.close(t.waker(), d); () };
                t.close(t.waker(), d);
                atomic_store(&out, 0, SeqCst)
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
