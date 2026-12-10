// corpus.md §5.R.8 A-disk-close-clean-descriptor ✅ R-Device clause 13 × decision 4508 on the root's `Loopback` tree (§4 *Device disk*): a close syncs only a descriptor written through since its last successful sync, so closing a clean descriptor of a file leaves another descriptor's writes to it unsynced, as natively, where no `fdatasync` runs; one path
// `a` is made holding `z` and the root synced; two write descriptors `f` and `g` are opened on it, `z` is written at 1 through `g`, and `f` is closed: `g`'s write is still unsynced (two ways: a one-byte write, the only one), a crash losing it leaves `a` one byte long (decision 4552).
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
//~ TRACE g's write unsynced, lost, one byte
// Writes `z` at 1 through `g`, closes `f`, another descriptor of the same file, and hands `g` back.
fn two[t: Disk](f: Fd, g: Fd, z: &Bytes) -> Fd {
    t.write(t.waker(), &g, z, 1usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), g); () };
    t.close(t.waker(), f) on_abort { t.close(t.waker(), g); () };
    g
}
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let a: Bytes[1] = bytes_new(1);
    put_str[p](&mut a, 0, "a");
    let z: Bytes[1] = bytes_new(1);
    put_str[p](&mut z, 0, "z");
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                make[t](&d, &a, &z) on_abort { t.close(t.waker(), d); () };
                t.sync(t.waker(), &d) on_abort { t.close(t.waker(), d); () };
                let fo = t.open(t.waker(), &d, &a, 2) on_abort { t.close(t.waker(), d); () };
                match fo {
                    Ok(f) => {
                        let go = t.open(t.waker(), &d, &a, 2) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        match go {
                            Ok(g) => {
                                let g = two[t](f, g, &z) on_abort { t.close(t.waker(), d); () };
                                check(disk_unsynced[lb](0 -% 1), 2, "g's write unsynced");
                                check(disk_settle[lb](0 -% 1, 0), 0, "lost");
                                t.close(t.waker(), g);
                                ()
                            },
                            Err(e) => { t.close(t.waker(), f); () }
                        }
                    },
                    Err(e) => ()
                };
                check(len[t](&d, &a), 1, "one byte") on_abort { t.close(t.waker(), d); () };
                t.close(t.waker(), d);
                atomic_store(&out, 0, SeqCst)
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
