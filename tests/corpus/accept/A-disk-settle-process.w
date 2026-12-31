// corpus.md §5.R.8 A-disk-settle-process ✅ R-Device clause 13 × clause 14 on the root's `Loopback` tree: an unsynced write or name change is in the page cache of the process whose op made it, the label of its op's continuation; `disk_settle[lb](who, how)` settles `who`'s items only, its name changes with every one sharing a directory with them, earlier or later, whoever made it, then each file holding a write of its; a sync that answers `Ok` makes the file's writes durable whoever made them; one path
// Labels 1 (A) and 2 (B) come from `slot_label` (`enter`). A writes `x` at 1 to `a`, B `y` at 1 to `b`: A's crash, lost, takes `a` back to one byte and leaves `b` two bytes long, B's write still unsynced (two ways for B, none left for A); B's crash, lost, then takes `b` back to one byte. A writes `x` at 1 and B `y` at 2 to `s`, which is synced: neither has anything unsynced, nor has the machine, and `s` keeps both. A creates `n` and B then `m` in the same directory: A's item holds both (three ways), and its crash, lost, takes both back. B creates `m` and A then `n`: A's item holds B's earlier creation too, and its crash, kept, leaves nothing unsynced, so no later crash of B's undoes what A's change rests on.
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
    once op mkdir(w: Waker, dir: &Fd, path: &Slice u8) -> Result<Unit, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op enter(l: Int) -> Int;
}
handler Tree[lb: Loopback](s: Slots[Unit, once]) for Disk shared strict cross {
    tail waker() { slot_new(self.s) }
    tail enter(l: Int) { slot_label(self.s, l) }
    once cwd(w: Waker) cont k { slot_submit[lb](self.s, w, k, op_cwd()) }
    once open(w: Waker, dir: &Fd, path: &Slice u8, flags: Int) cont k { slot_submit[lb](self.s, w, k, op_openat(dir, path, flags, 0o644)) }
    once write(w: Waker, f: &Fd, b: &Slice u8, off: usize) cont k { slot_submit[lb](self.s, w, k, op_write_at(f, b, off)) }
    once read(w: Waker, f: &Fd, b: &mut Slice u8, off: usize) cont k { slot_submit[lb](self.s, w, k, op_read_at(f, b, off)) }
    once sync(w: Waker, f: &Fd) cont k { slot_submit[lb](self.s, w, k, op_sync(f)) }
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
//~ TRACE A's write unsynced, A settled, a one byte, b's write read, B's still unsynced, B settled, b one byte, s synced, nothing of A's, nothing of B's, nothing at all, s keeps both, A's names, A's names settled, n gone, m gone, B's earlier name with A's, A's names kept, nothing left, n there, m there
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let a: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut a), 0, "a");
    let b: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut b), 0, "b");
    let s: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut s), 0, "s");
    let n: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut n), 0, "n");
    let m: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut m), 0, "m");
    let x: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut x), 0, "x");
    let y: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut y), 0, "y");
    let z: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut z), 0, "z");
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                make[t](&d, array_view(&a), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                make[t](&d, array_view(&b), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                make[t](&d, array_view(&s), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                t.sync(t.waker(), &d) on_abort { t.close(t.waker(), d); () };
                let fo = t.open(t.waker(), &d, array_view(&a), 2) on_abort { t.close(t.waker(), d); () };
                match fo {
                    Ok(fa) => {
                        let go = t.open(t.waker(), &d, array_view(&b), 2) on_abort { t.close(t.waker(), fa); t.close(t.waker(), d); () };
                        match go {
                            Ok(fb) => {
                                let old = t.enter(1);
                                t.write(t.waker(), &fa, array_view(&x), 1usize) on_abort { t.close(t.waker(), fa); t.close(t.waker(), fb); t.close(t.waker(), d); () };
                                let one = t.enter(2);
                                t.write(t.waker(), &fb, array_view(&y), 1usize) on_abort { t.close(t.waker(), fa); t.close(t.waker(), fb); t.close(t.waker(), d); () };
                                let two = t.enter(old);
                                check(disk_unsynced[lb](1), 2, "A's write unsynced");
                                check(disk_settle[lb](1, 0), 0, "A settled");
                                check(len[t](&d, array_view(&a)), 1, "a one byte") on_abort { t.close(t.waker(), fa); t.close(t.waker(), fb); t.close(t.waker(), d); () };
                                check(len[t](&d, array_view(&b)), 2, "b's write read") on_abort { t.close(t.waker(), fa); t.close(t.waker(), fb); t.close(t.waker(), d); () };
                                check(disk_unsynced[lb](2), 2, "B's still unsynced");
                                check(disk_settle[lb](2, 0), 0, "B settled");
                                check(len[t](&d, array_view(&b)), 1, "b one byte") on_abort { t.close(t.waker(), fa); t.close(t.waker(), fb); t.close(t.waker(), d); () };
                                t.close(t.waker(), fb);
                                ()
                            },
                            Err(e) => event("wrong")
                        };
                        t.close(t.waker(), fa);
                        ()
                    },
                    Err(e) => event("wrong")
                };
                let so = t.open(t.waker(), &d, array_view(&s), 2) on_abort { t.close(t.waker(), d); () };
                match so {
                    Ok(fs) => {
                        let old = t.enter(1);
                        t.write(t.waker(), &fs, array_view(&x), 1usize) on_abort { t.close(t.waker(), fs); t.close(t.waker(), d); () };
                        let one = t.enter(2);
                        t.write(t.waker(), &fs, array_view(&y), 2usize) on_abort { t.close(t.waker(), fs); t.close(t.waker(), d); () };
                        let two = t.enter(old);
                        let synced = t.sync(t.waker(), &fs) on_abort { t.close(t.waker(), fs); t.close(t.waker(), d); () };
                        match synced { Ok(u) => event("s synced"), Err(e) => event("wrong") };
                        check(disk_unsynced[lb](1), 0, "nothing of A's");
                        check(disk_unsynced[lb](2), 0, "nothing of B's");
                        check(disk_settle[lb](0 -% 1, 0), 0, "nothing at all");
                        check(len[t](&d, array_view(&s)), 3, "s keeps both") on_abort { t.close(t.waker(), fs); t.close(t.waker(), d); () };
                        t.close(t.waker(), fs);
                        ()
                    },
                    Err(e) => event("wrong")
                };
                let old = t.enter(1);
                make[t](&d, array_view(&n), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                let one = t.enter(2);
                make[t](&d, array_view(&m), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                let two = t.enter(old);
                check(disk_unsynced[lb](1), 3, "A's names");
                check(disk_settle[lb](1, 0), 0, "A's names settled");
                check(len[t](&d, array_view(&n)), 0 -% 1, "n gone") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, array_view(&m)), 0 -% 1, "m gone") on_abort { t.close(t.waker(), d); () };
                let old = t.enter(2);
                make[t](&d, array_view(&m), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                let one = t.enter(1);
                make[t](&d, array_view(&n), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                let two = t.enter(old);
                check(disk_unsynced[lb](1), 3, "B's earlier name with A's");
                check(disk_settle[lb](1, 1), 0, "A's names kept");
                check(disk_unsynced[lb](0 -% 1), 0, "nothing left");
                check(len[t](&d, array_view(&n)), 1, "n there") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, array_view(&m)), 1, "m there") on_abort { t.close(t.waker(), d); () };
                t.close(t.waker(), d);
                atomic_store(&out, 0, SeqCst)
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
