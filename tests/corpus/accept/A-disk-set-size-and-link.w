// corpus.md §5.R.8 A-disk-set-size-and-link ✅ R-Device clause 13 over `op_set_size` and `op_linkat` on the root's `Loopback` tree (§4 *Device disk*): a length changed since the last sync goes back whole with a crash, or is kept, and never tears, two ways; the close of the descriptor it was changed through makes it durable. A second name of a file is a change of names, which a crash takes back and the file keeps its first
// --- shared setup ---
effect Disk {
    tail op waker() -> Waker;
    once op cwd(w: Waker) -> Result<Fd, Int>;
    once op open(w: Waker, dir: &Fd, path: &Slice u8, flags: Int) -> Result<Fd, Int>;
    once op write(w: Waker, f: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    once op read(w: Waker, f: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;
    once op sync(w: Waker, f: &Fd) -> Result<Unit, Int>;
    once op set_size(w: Waker, f: &Fd, n: usize) -> Result<Unit, Int>;
    once op link(w: Waker, dir: &Fd, from: &Slice u8, to: &Slice u8) -> Result<Unit, Int>;
    once op size(w: Waker, f: &Fd) -> Result<usize, Int>;
    once op rename(w: Waker, dir: &Fd, from: &Slice u8, to: &Slice u8) -> Result<Unit, Int>;
    once op remove(w: Waker, dir: &Fd, path: &Slice u8) -> Result<Unit, Int>;
    once op mkdir(w: Waker, dir: &Fd, path: &Slice u8) -> Result<Unit, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Tree[lb: Loopback](s: Slots[Unit, once]) for Disk shared strict cross {
    tail waker() { slot_new(self.s) }
    once cwd(w: Waker) cont k { slot_submit[lb](self.s, w, k, op_cwd()) }
    once open(w: Waker, dir: &Fd, path: &Slice u8, flags: Int) cont k { slot_submit[lb](self.s, w, k, op_openat(dir, path, flags, 0o644)) }
    once write(w: Waker, f: &Fd, b: &Slice u8, off: usize) cont k { slot_submit[lb](self.s, w, k, op_write_at(f, b, off)) }
    once read(w: Waker, f: &Fd, b: &mut Slice u8, off: usize) cont k { slot_submit[lb](self.s, w, k, op_read_at(f, b, off)) }
    once sync(w: Waker, f: &Fd) cont k { slot_submit[lb](self.s, w, k, op_sync(f)) }
    once set_size(w: Waker, f: &Fd, n: usize) cont k { slot_submit[lb](self.s, w, k, op_set_size(f, n, 0)) }
    once link(w: Waker, dir: &Fd, from: &Slice u8, to: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_linkat(dir, from, to)) }
    once size(w: Waker, f: &Fd) cont k { slot_submit[lb](self.s, w, k, op_size(f)) }
    once rename(w: Waker, dir: &Fd, from: &Slice u8, to: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_renameat(dir, from, to, 0)) }
    once remove(w: Waker, dir: &Fd, path: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_removeat(dir, path)) }
    once mkdir(w: Waker, dir: &Fd, path: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_mkdirat(dir, path, 0o755)) }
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
//~ TRACE two ways, lost, three bytes, two ways, kept, one byte, two names, one of them lost, no b, a still, the close synced it, four bytes
// `a` opened to write and made `n` long.
fn on[t: Disk](d: &Fd, n: usize) -> Result<Fd, Int> {
    match t.open(t.waker(), d, b"a", 2) {
        Ok(f) => {
            t.set_size(t.waker(), &f, n) on_abort { t.close(t.waker(), f); () };
            Ok<Fd, Int>(f)
        },
        Err(e) => Err<Fd, Int>(e)
    }
}
// `a` made `n` long, and a crash that leaves it as `how` says before the descriptor closes.
fn crashed[t: Disk, lb: Loopback portable](d: &Fd, n: usize, how: Int, what: Str) -> Unit {
    match on[t](d, n) {
        Ok(f) => {
            check(disk_unsynced[lb](0 -% 1), 2, "two ways");
            check(disk_settle[lb](0 -% 1, how), 0, what);
            t.close(t.waker(), f);
            ()
        },
        Err(e) => event("wrong")
    }
}
fn main[lb: Loopback portable, al: Alloc]() -> Int {
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                make[t](&d, b"a", b"abc") on_abort { t.close(t.waker(), d); () };
                t.sync(t.waker(), &d) on_abort { t.close(t.waker(), d); () };
                crashed[t, lb](&d, 1usize, 0, "lost") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, b"a"), 3, "three bytes") on_abort { t.close(t.waker(), d); () };
                crashed[t, lb](&d, 1usize, 1, "kept") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, b"a"), 1, "one byte") on_abort { t.close(t.waker(), d); () };
                t.link(t.waker(), &d, b"a", b"b") on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 2, "two names");
                check(disk_settle[lb](0 -% 1, 0), 0, "one of them lost");
                check(len[t](&d, b"b"), 0 -% 1, "no b") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, b"a"), 1, "a still") on_abort { t.close(t.waker(), d); () };
                let r = on[t](&d, 4usize) on_abort { t.close(t.waker(), d); () };
                match r {
                    Ok(f) => { t.close(t.waker(), f) on_abort { t.close(t.waker(), d); () }; () },
                    Err(e) => event("wrong")
                };
                check(disk_unsynced[lb](0 -% 1), 0, "the close synced it");
                check(len[t](&d, b"a"), 4, "four bytes") on_abort { t.close(t.waker(), d); () };
                t.close(t.waker(), d);
                ()
            },
            Err(e) => event("wrong")
        }
    };
    0
}
