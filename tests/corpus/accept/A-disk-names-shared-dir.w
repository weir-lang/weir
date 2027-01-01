// corpus.md §5.R.8 A-disk-names-shared-dir ✅ R-Device clause 13 on the root's `Loopback` tree (§4 *Device disk*): a sync of a directory makes durable each earlier name change sharing a directory with one it makes durable, so a crash never takes back a change a durable one rests on; one path
// `a` is made and the root synced; `a` is renamed to `b` in the root, then `b` to `s/c`, and only `s` is synced: the second rename is durable, and so is the first, which shares the root with it, so nothing is left to settle and a crash leaves the file under `s/c` alone. Without the second half of the rule a crash taking the first rename back would name the file twice, `a` and `s/c` (decision 4552).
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
//~ TRACE synced, nothing left, settled, a gone, b gone, s/c there
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let a: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut a), 0, "a");
    let b: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut b), 0, "b");
    let s: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut s), 0, "s");
    let sc: Array[3] u8 = array_repeat(0u8, 3);
    put_str[p](array_view_mut(&mut sc), 0, "s/c");
    let z: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut z), 0, "z");
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                make[t](&d, array_view(&a), array_view(&z)) on_abort { t.close(t.waker(), d); () };
                t.mkdir(t.waker(), &d, array_view(&s)) on_abort { t.close(t.waker(), d); () };
                t.sync(t.waker(), &d) on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 0, "synced");
                t.rename(t.waker(), &d, array_view(&a), array_view(&b)) on_abort { t.close(t.waker(), d); () };
                t.rename(t.waker(), &d, array_view(&b), array_view(&sc)) on_abort { t.close(t.waker(), d); () };
                let sd = t.open(t.waker(), &d, array_view(&s), 33) on_abort { t.close(t.waker(), d); () };
                match sd {
                    Ok(e) => {
                        t.sync(t.waker(), &e) on_abort { t.close(t.waker(), e); t.close(t.waker(), d); () };
                        t.close(t.waker(), e);
                        ()
                    },
                    Err(x) => event("wrong")
                };
                check(disk_unsynced[lb](0 -% 1), 0, "nothing left");
                check(disk_settle[lb](0 -% 1, 0), 0, "settled");
                check(len[t](&d, array_view(&a)), 0 -% 1, "a gone") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, array_view(&b)), 0 -% 1, "b gone") on_abort { t.close(t.waker(), d); () };
                check(len[t](&d, array_view(&sc)), 1, "s/c there") on_abort { t.close(t.waker(), d); () };
                t.close(t.waker(), d);
                atomic_store(&out, 0, SeqCst)
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
