// corpus.md §5.K.196 A-mut-gate-disk-settle-memory ✅ R-Device clause 13: a crash that keeps a file's unsynced write gives back the bytes it held and charges what it now holds, so settling a 256 KiB file 520 times holds the file once (trace `settled`, value 0)
// (kills `src/interp/files.rs:1382:29: replace - with + in M<'a, 'p, 't>::settle_file`, as of 84896eb4, under which each settle charged the file's bytes twice more and the run ended inconclusive, its memory limit exhausted)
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
//~ TRACE settled
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let name: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut name), 0, "f");
    let big: Array[262144] u8 = array_repeat(0u8, 262144);
    let a: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut a), 0, "a");
    let out = atomic(1);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                let opened = t.open(t.waker(), &d, array_view(&name), 7) on_abort { t.close(t.waker(), d); () };
                match opened {
                    Ok(f) => {
                        t.write(t.waker(), &f, array_view(&big), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        t.sync(t.waker(), &f) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                        let i = 0;
                        loop {
                            if i == 520 { break () } else { () };
                            t.write(t.waker(), &f, array_view(&a), 0usize) on_abort { t.close(t.waker(), f); t.close(t.waker(), d); () };
                            let n = disk_settle[lb](0 -% 1, 1);
                            i = i +% 1;
                        };
                        event("settled");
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
