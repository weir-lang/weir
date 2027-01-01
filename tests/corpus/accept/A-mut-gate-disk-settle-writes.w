// corpus.md §5.K.196 A-mut-gate-disk-settle-writes ✅ R-Device clause 13 on the root's `Loopback` tree: an overwrite to the old end settles four ways and a crash puts back what it overwrote; a crash losing writes loses each; only the last write not doomed tears; the first sync after a failed one reports it (`Err(5)`) and the next keeps unsynced exactly the bytes the disk lacks, none when the doomed write changed nothing; a zero-length write and its descriptor's close sync nothing
// (kills `src/interp/files.rs:1128:48: replace + with * in M<'a, 'p, 't>::file_write`, `1520:35: replace > with >= in file_outcomes`, `1536:23: replace == with != in settle_writes`, `1556:35: replace match guard Some(i) == last with true in settle_writes`, `1600:30: replace != with == in synced`, `1602:12: replace < with <= in synced`, `1121:25: replace > with >= in M<'a, 'p, 't>::file_write`, as of 84896eb4, under which: the overwrite of `ab` by `xy` kept no old bytes, so `lost` left `x` (`a back` wrong); an overwrite ending at the old end counted a fifth way (`four ways` wrong); `lost` kept every write but the last (`both lost` wrong); `ef`, not the last, was torn too (`ef whole` wrong); the doomed `xb` over `ab` was kept from its first equal byte, so `kept` left `x` (`a again` wrong); a doomed `ab` over `ab` stayed as a zero-length doomed write (`nothing doomed` wrong); the zero-length write through `g` made its close sync `f`'s `xy` (`still unsynced` wrong))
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
// --- case ---
//~ OUTCOME value 0
//~ TRACE four ways, lost, a back, lost, both lost, doomed, torn, ef whole, doomed, reported, kept, a again, doomed, reported, nothing doomed, still unsynced
// A sync's errno, 0 when it succeeds: the first after a failed one reports it (`EIO`, 5).
fn errno_of(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let name: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut name), 0, "f");
    let ab: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut ab), 0, "ab");
    let xy: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut xy), 0, "xy");
    let xb: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut xb), 0, "xb");
    let cd: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut cd), 0, "cd");
    let ef: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut ef), 0, "ef");
    let gh: Array[2] u8 = array_repeat(0u8, 2);
    put_str[p](array_view_mut(&mut gh), 0, "gh");
    let a: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut a), 0, "a");
    let b: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut b), 0, "b");
    let none: Array[0] u8 = array_repeat(0u8, 0);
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
                        t.write(t.waker(), &f, array_view(&xy), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_unsynced[lb](0 -% 1), 4, "four ways");
                        check(disk_settle[lb](0 -% 1, 0), 0, "lost");
                        check(at_byte[t](&f, 0usize), 97, "a back") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&a), 2usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&b), 3usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_settle[lb](0 -% 1, 0), 0, "lost");
                        check(count(t.size(t.waker(), &f)), 2, "both lost") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&cd), 2usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&f, 0), 1, "doomed");
                        t.write(t.waker(), &f, array_view(&ef), 4usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&gh), 6usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_settle[lb](0 -% 1, 2), 0, "torn");
                        check(at_byte[t](&f, 5usize), 102, "ef whole") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&xb), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&f, 0), 1, "doomed");
                        check(errno_of(t.sync(t.waker(), &f)), 5, "reported") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.sync(t.waker(), &f) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_settle[lb](0 -% 1, 1), 0, "kept");
                        check(at_byte[t](&f, 0usize), 97, "a again") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.write(t.waker(), &f, array_view(&ab), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_lose[lb](&f, 0), 1, "doomed");
                        check(errno_of(t.sync(t.waker(), &f)), 5, "reported") on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.sync(t.waker(), &f) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        check(disk_unsynced[lb](0 -% 1), 0, "nothing doomed");
                        t.write(t.waker(), &f, array_view(&xy), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        let other = t.open(t.waker(), &d, array_view(&name), 3) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        match other {
                            Ok(g) => {
                                t.write(t.waker(), &g, array_view(&none), 0usize) on_abort { t.close(t.waker(), g); t.close(t.waker(), f); t.close(t.waker(), d); () };
                                t.close(t.waker(), g);
                                check(disk_unsynced[lb](0 -% 1), 4, "still unsynced")
                            },
                            Err(e) => event("wrong")
                        };
                        t.close(t.waker(), f);
                        atomic_store(&out, 0, SeqCst)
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
