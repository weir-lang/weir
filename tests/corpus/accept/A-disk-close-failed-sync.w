// corpus.md §5.R.8 A-disk-close-failed-sync ✅ R-Device clause 13 × decision 4508 on the root's `Loopback` tree: a close syncs a descriptor written through since its last successful sync, and that sync, as any, leaves what a failed sync doomed unsynced, so a crash still takes it back; a close after a crash took the writes back has nothing left to make durable; one path
// `ab` is written to a new file and doomed by `disk_lose` (its sync failed); the close succeeds and syncs, but one way is left, and a crash keeping everything takes `ab` back (size 0). `cd` is then written and lost by a crash; the close succeeds and nothing is left to settle.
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
//~ TRACE doomed, closed, one way, kept, ab lost, cd lost, empty, closed, none to settle
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let name: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut name), 0, "f");
    let ab: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut ab), 0, "ab");
    let cd: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut cd), 0, "cd");
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                let opened = t.open(t.waker(), &d, array_view(&name), 7) on_abort { t.close(t.waker(), d); () };
                match opened {
                    Ok(f) => {
                        t.sync(t.waker(), &d) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&ab), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&f, 0), 1, "doomed");
                        match t.close(t.waker(), f) { Ok(u) => event("closed"), Err(e) => event("wrong") };
                        check(disk_unsynced[lb](0 -% 1), 1, "one way");
                        check(disk_settle[lb](0 -% 1, 1), 0, "kept");
                        let again = t.open(t.waker(), &d, array_view(&name), 3) on_abort { t.close(t.waker(), d); () };
                        match again {
                            Ok(g) => {
                                check(count(t.size(t.waker(), &g)), 0, "ab lost") on_abort { t.close(t.waker(), g); t.close(t.waker(), d); () };
                                t.write(t.waker(), &g, array_view(&cd), 0usize) on_abort { t.close(t.waker(), g); t.close(t.waker(), d); () };
                                check(disk_settle[lb](0 -% 1, 0), 0, "cd lost");
                                check(count(t.size(t.waker(), &g)), 0, "empty") on_abort { t.close(t.waker(), g); t.close(t.waker(), d); () };
                                match t.close(t.waker(), g) { Ok(u) => event("closed"), Err(e) => event("wrong") };
                                check(disk_unsynced[lb](0 -% 1), 0, "none to settle");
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
