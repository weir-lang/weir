// corpus.md §5.R.6 A-io-cancel-all-drain ✅ `slot_cancel_all` in the drain marks every in-flight `once` op cancellable; a cancelled `openat` unwinds through its guard (1000), a completed one runs the body (1)

// --- shared setup ---
effect Dev {
    tail op waker() -> Waker;
    once op openat(w: Waker, flags: Int) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Files[rx: Reactor, th: Threads](s: Slots[Unit, once], d: &Fd, p: &Slice u8) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once openat(w: Waker, flags: Int) cont k { slot_submit[rx](self.s, w, k, op_openat(self.d, self.p, flags, 0o644)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    slot_cancel_all[rx](self.s);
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
// --- case ---
// The drain cancels whatever is in flight before it reaps, so a submitted `openat` may be cancelled (1000) or completed (1); an op never submitted is never cancelled.
//~ OUTCOMES value 1 | value 1000
fn main[rx: Reactor, th: Threads, al: Alloc, sy: Sys]() -> Int {
    let p: Array[1] u8 = array_repeat(0u8, 1);
    let named = byte_put(array_view_mut(&mut p), 0, 102u8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = {
                let got = atomic(0);
                with ex = Files[rx, th](slots[al](), &d, array_view(&p)) {
                    ex.spawn(|| -> Unit {
                        let r = ex.openat(ex.waker(), 15) on_abort { let o = fetch_add(&got, 1000, SeqCst); () };
                        match r {
                            Ok(fd) => {
                                ex.close(ex.waker(), fd);
                                let o = fetch_add(&got, 1, SeqCst);
                                ()
                            },
                            Err(e) => ()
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
