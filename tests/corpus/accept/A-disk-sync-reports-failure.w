// corpus.md §5.R.8 A-disk-sync-reports-failure ✅ R-Device clause 13 on the root's `Loopback` tree: `disk_lose[lb](f, how)` leaves an error the next `op_sync` through each descriptor of `f`'s file or directory open at the failure reports, `Err(5)`, changing nothing else, as Linux's errseq reports a writeback error once to each open file description; a descriptor opened before any reported it owes it too, one opened after does not; the sync after it succeeds, and what was doomed stays doomed; a crash settling the file or the directory's names takes the node's error, not a descriptor's; one path
// `ab` written to `f` through one descriptor while another is open, and doomed: `f`'s next sync answers 5 and the one after it 0, the other descriptor's 5, a descriptor opened after them 0, `ab` still unsynced (one way), and a crash keeping everything takes it. `cd` written and doomed, a descriptor opened, then a crash: `f`'s next sync answers 5, a descriptor opened after the crash 0, the one opened before it 5. `n` created and the directory's sync failed: its next sync answers 5, the one after it 0, the creation still doomed.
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
//~ TRACE doomed, reported, still doomed, synced, reported to each, seen before the open, doomed stays, kept, doomed, crash, the crash leaves it to f, crash took the node's, opened before anyone saw it, created, names doomed, dir reported, dir synced, n doomed, settled
// A sync's errno, 0 when it succeeds.
fn errno_of(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
// Opens `path` beneath `d` anew and syncs it: the sync's errno, -1 when the open fails.
fn sync_new[t: Disk](d: &Fd, path: &Slice u8) -> Int {
    match t.open(t.waker(), d, path, 3) {
        Ok(g) => {
            let e = errno_of(t.sync(t.waker(), &g)) on_abort { t.close(t.waker(), g); () };
            t.close(t.waker(), g);
            e
        },
        Err(x) => 0 -% 1
    }
}
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let name: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut name), 0, "f");
    let n: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut n), 0, "n");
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
                        let other = t.open(t.waker(), &d, array_view(&name), 3) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        match other {
                            Ok(g) => {
                                check(disk_lose[lb](&f, 0), 1, "doomed");
                                check(errno_of(t.sync(t.waker(), &f)), 5, "reported") on_abort { t.close(t.waker(), g); t.close(t.waker(), f); t.close(t.waker(), d); () };
                                check(disk_unsynced[lb](0 -% 1), 1, "still doomed");
                                check(errno_of(t.sync(t.waker(), &f)), 0, "synced") on_abort { t.close(t.waker(), g); t.close(t.waker(), f); t.close(t.waker(), d); () };
                                check(errno_of(t.sync(t.waker(), &g)), 5, "reported to each") on_abort { t.close(t.waker(), g); t.close(t.waker(), f); t.close(t.waker(), d); () };
                                t.close(t.waker(), g);
                                ()
                            },
                            Err(e) => event("wrong")
                        };
                        check(sync_new[t](&d, array_view(&name)), 0, "seen before the open") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_unsynced[lb](0 -% 1), 1, "doomed stays");
                        check(disk_settle[lb](0 -% 1, 1), 0, "kept");
                        t.write(t.waker(), &f, array_view(&cd), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&f, 0), 1, "doomed");
                        let early = t.open(t.waker(), &d, array_view(&name), 3) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        match early {
                            Ok(g) => {
                                check(disk_settle[lb](0 -% 1, 0), 0, "crash");
                                check(errno_of(t.sync(t.waker(), &f)), 5, "the crash leaves it to f") on_abort { t.close(t.waker(), g); t.close(t.waker(), f); t.close(t.waker(), d); () };
                                check(sync_new[t](&d, array_view(&name)), 0, "crash took the node's") on_abort { t.close(t.waker(), g); t.close(t.waker(), f); t.close(t.waker(), d); () };
                                check(errno_of(t.sync(t.waker(), &g)), 5, "opened before anyone saw it") on_abort { t.close(t.waker(), g); t.close(t.waker(), f); t.close(t.waker(), d); () };
                                t.close(t.waker(), g);
                                ()
                            },
                            Err(e) => event("wrong")
                        };
                        t.close(t.waker(), f);
                        ()
                    },
                    Err(e) => event("wrong")
                };
                let made = t.open(t.waker(), &d, array_view(&n), 7) on_abort { t.close(t.waker(), d); () };
                match made {
                    Ok(g) => { event("created"); t.close(t.waker(), g); () },
                    Err(e) => event("wrong")
                };
                check(disk_lose[lb](&d, 0), 1, "names doomed");
                check(errno_of(t.sync(t.waker(), &d)), 5, "dir reported") on_abort { t.close(t.waker(), d); () };
                check(errno_of(t.sync(t.waker(), &d)), 0, "dir synced") on_abort { t.close(t.waker(), d); () };
                check(disk_unsynced[lb](0 -% 1), 1, "n doomed");
                check(disk_settle[lb](0 -% 1, 1), 0, "settled");
                t.close(t.waker(), d);
                atomic_store(&out, 0, SeqCst)
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
