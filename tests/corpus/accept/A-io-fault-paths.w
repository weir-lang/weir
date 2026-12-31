// corpus.md §5.R.6 A-io-fault-paths ✅ With one injected fault per path, a faulted `write_at` or `read_at` reports its errno while an `openat` and a `close` never fault; the outcome set pins which ops fault

// --- shared setup ---
effect Dev {
    tail op waker() -> Waker;
    once op openat(w: Waker, flags: Int) -> Result<Fd, Int>;
    once op write_at(w: Waker, c: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    once op read_at(w: Waker, c: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op stop(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Files[rx: Reactor, th: Threads](s: Slots[Unit, once], d: &Fd, p: &Slice u8) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once openat(w: Waker, flags: Int) cont k { slot_submit[rx](self.s, w, k, op_openat(self.d, self.p, flags, 0o644)) }
    once write_at(w: Waker, c: &Fd, b: &Slice u8, off: usize) cont k { slot_submit[rx](self.s, w, k, op_write_at(c, b, off)) }
    once read_at(w: Waker, c: &Fd, b: &mut Slice u8, off: usize) cont k { slot_submit[rx](self.s, w, k, op_read_at(c, b, off)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
    tail stop(w: Waker) { slot_cancel[rx](self.s, w) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
//~ IO-FAULTS 1
// --- case ---
// A clean path adds the `read_at` count `1`; a faulted `write_at` leaves the file empty, so the `read_at` count is `0` and the path adds 100; a faulted `read_at` adds 200. `openat` and `close` never fault, so no path ends at 1000 (the `openat` error arm).
//~ OUTCOMES value 1 | value 100 | value 200
fn main[rx: Reactor, th: Threads, al: Alloc, sy: Sys]() -> Int {
    let p: Array[1] u8 = array_repeat(0u8, 1);
    let named = byte_put(array_view_mut(&mut p), 0, 102u8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = {
                let got = atomic(0);
                with ex = Files[rx, th](slots[al](), &d, array_view(&p)) {
                    ex.spawn(|| -> Unit {
                        match ex.openat(ex.waker(), 15) {
                            Ok(fd) => {
                                let b = array_repeat(0u8, 1);
                                let w = ex.write_at(ex.waker(), &fd, array_view(&b), 0usize) on_abort { ex.close(ex.waker(), fd); () };
                                let c = match w {
                                    Ok(n) => 0,
                                    Err(e) => 100
                                };
                                let r = array_repeat(0u8, 1);
                                let x = ex.read_at(ex.waker(), &fd, array_view_mut(&mut r), 0usize) on_abort { ex.close(ex.waker(), fd); () };
                                let d = match x {
                                    Ok(n) => { if n == 1usize { 1 } else { 0 } },
                                    Err(e) => 200
                                };
                                let o = fetch_add(&got, c +% d, SeqCst);
                                ex.close(ex.waker(), fd);
                                event("done")
                            },
                            Err(e) => {
                                let o = fetch_add(&got, 1000, SeqCst);
                                event("open")
                            }
                        }
                    });
                    ()
                };
                atomic_load(&got, SeqCst)
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
