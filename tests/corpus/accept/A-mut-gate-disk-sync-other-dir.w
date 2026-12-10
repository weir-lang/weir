// corpus.md §5.K.196 A-mut-gate-disk-sync-other-dir ✅ R-Device clause 13 on the root's `Loopback` tree: a sync of directory `s` makes durable the creation of `s/x`, not that of `u/y`, which shares no directory with it: `u/y` stays unsynced (kept or taken back, two ways) and the crash takes it back
// (kills `src/interp/files.rs:164:9: replace NameChange::shares -> bool with true`, as of 84896eb4, under which a sync of any directory made every name change durable: nothing was left unsynced and `u/y` survived the crash)
// --- shared setup ---
effect Disk {
    tail op waker() -> Waker;
    once op cwd(w: Waker) -> Result<Fd, Int>;
    once op open(w: Waker, dir: &Fd, path: &Bytes, flags: Int) -> Result<Fd, Int>;
    once op write(w: Waker, f: &Fd, b: &Bytes, off: usize) -> Result<usize, Int>;
    once op read(w: Waker, f: &Fd, b: &mut Bytes, off: usize) -> Result<usize, Int>;
    once op sync(w: Waker, f: &Fd) -> Result<Unit, Int>;
    once op size(w: Waker, f: &Fd) -> Result<usize, Int>;
    once op rename(w: Waker, dir: &Fd, from: &Bytes, to: &Bytes) -> Result<Unit, Int>;
    once op remove(w: Waker, dir: &Fd, path: &Bytes) -> Result<Unit, Int>;
    once op mkdir(w: Waker, dir: &Fd, path: &Bytes) -> Result<Unit, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Tree[lb: Loopback](s: Slots[Unit, once]) for Disk shared strict cross {
    tail waker() { slot_new(self.s) }
    once cwd(w: Waker) cont k { slot_submit[lb](self.s, w, k, op_cwd()) }
    once open(w: Waker, dir: &Fd, path: &Bytes, flags: Int) cont k { slot_submit[lb](self.s, w, k, op_openat(dir, path, flags)) }
    once write(w: Waker, f: &Fd, b: &Bytes, off: usize) cont k { slot_submit[lb](self.s, w, k, op_write_at(f, b, off)) }
    once read(w: Waker, f: &Fd, b: &mut Bytes, off: usize) cont k { slot_submit[lb](self.s, w, k, op_read_at(f, b, off)) }
    once sync(w: Waker, f: &Fd) cont k { slot_submit[lb](self.s, w, k, op_sync(f)) }
    once size(w: Waker, f: &Fd) cont k { slot_submit[lb](self.s, w, k, op_size(f)) }
    once rename(w: Waker, dir: &Fd, from: &Bytes, to: &Bytes) cont k { slot_submit[lb](self.s, w, k, op_renameat(dir, from, to)) }
    once remove(w: Waker, dir: &Fd, path: &Bytes) cont k { slot_submit[lb](self.s, w, k, op_removeat(dir, path)) }
    once mkdir(w: Waker, dir: &Fd, path: &Bytes) cont k { slot_submit[lb](self.s, w, k, op_mkdirat(dir, path)) }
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
fn len[t: Disk](d: &Fd, path: &Bytes) -> Int {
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
fn make[t: Disk](d: &Fd, path: &Bytes, b: &Bytes) -> Unit {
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
//~ TRACE synced, u/y unsynced, settled, s/x there, u/y gone
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let s: Bytes[1] = bytes_new(1);
    put_str[p](&mut s, 0, "s");
    let u: Bytes[1] = bytes_new(1);
    put_str[p](&mut u, 0, "u");
    let sx: Bytes[3] = bytes_new(3);
    put_str[p](&mut sx, 0, "s/x");
    let uy: Bytes[3] = bytes_new(3);
    put_str[p](&mut uy, 0, "u/y");
    let z: Bytes[1] = bytes_new(1);
    put_str[p](&mut z, 0, "z");
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                t.mkdir(t.waker(), &d, &s) on_abort { t.close(t.waker(), d); () };
                t.mkdir(t.waker(), &d, &u) on_abort { t.close(t.waker(), d); () };
                t.sync(t.waker(), &d) on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 0, "synced");
                make[t](&d, &sx, &z) on_abort { t.close(t.waker(), d); () };
                make[t](&d, &uy, &z) on_abort { t.close(t.waker(), d); () };
                let sd = t.open(t.waker(), &d, &s, 33) on_abort { t.close(t.waker(), d); () };
                match sd {
                    Ok(e) => {
                        t.sync(t.waker(), &e) on_abort { t.close(t.waker(), e); t.close(t.waker(), d); () };
                        t.close(t.waker(), e);
                        ()
                    },
                    Err(x) => event("wrong")
                };
                check(disk_unsynced[lb](0 -% 1), 2, "u/y unsynced");
                check(disk_settle[lb](0 -% 1, 0), 0, "settled");
                check(len[t](&d, &sx), 1, "s/x there") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, &uy), 0 -% 1, "u/y gone") on_abort { t.close(t.waker(), d); () };
                t.close(t.waker(), d);
                atomic_store(&out, 0, SeqCst)
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
