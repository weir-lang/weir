// corpus.md §5.K.203 A-disk-settle-process-dirs ✅ R-Device clause 13 × clause 14 on the root's `Loopback` tree: a process's item of unsynced names is the name changes its own ops made, with those sharing a directory with them; another process's change in another directory stays out of it
// (kills `src/interp/files.rs:1343:71: replace == with != in M<'a, 'p, 't>::item_names`; decision 6339) `p` and `q` are made and the root synced. A (label 1) creates `p/n`, then B (label 2) `q/m`: they share no directory, so A's item is its creation alone (two ways) and its crash, lost, takes back `n` and leaves `m`, whose creation is still B's item. An item read as the other processes' changes would take back `m` instead.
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
//~ TRACE A's name alone, A's name settled, n gone, m there, B's name left
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let pd: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut pd), 0, "p");
    let qd: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut qd), 0, "q");
    let n: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut n), 0, "p/n");
    let m: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut m), 0, "q/m");
    let z: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut z), 0, "z");
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                t.mkdir(t.waker(), &d, array_view(&pd)) on_abort { t.close(t.waker(), d); () };
                t.mkdir(t.waker(), &d, array_view(&qd)) on_abort { t.close(t.waker(), d); () };
                t.sync(t.waker(), &d) on_abort { t.close(t.waker(), d); () };
                let old = t.enter(1);
                make[t](&d, array_view(&n), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                let one = t.enter(2);
                make[t](&d, array_view(&m), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                let two = t.enter(old);
                check(disk_unsynced[lb](1), 2, "A's name alone");
                check(disk_settle[lb](1, 0), 0, "A's name settled");
                check(len[t](&d, array_view(&n)), 0 -% 1, "n gone") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, array_view(&m)), 1, "m there") on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](2), 2, "B's name left");
                t.close(t.waker(), d);
                atomic_store(&out, 0, SeqCst)
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
