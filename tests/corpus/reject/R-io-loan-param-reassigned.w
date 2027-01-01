// corpus.md §5.R.6 R-io-loan-param-reassigned ❌ R-Device
// The clause points its borrow parameter `b` at its own parameter `off` and lends that: the clause's storage dies when it returns, while the device reads it at completion (borrow-liveness). R-Device clause 3 judges the operand's origins, not its name (decision 385; found by the mutation fuzzer, seed 6844).

// --- shared setup ---
effect Dev {
    tail op waker() -> Waker;
    once op openat(w: Waker, flags: Int) -> Result<Fd, Int>;
    once op write_at(w: Waker, c: &Fd, b: &Array[1] u8, off: Array[1] u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Files[rx: Reactor, th: Threads](s: Slots[Unit, once], d: &Fd, p: &Slice u8) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once openat(w: Waker, flags: Int) cont k { slot_submit[rx](self.s, w, k, op_openat(self.d, self.p, flags, 0o644)) }
    once write_at(w: Waker, c: &Fd, b: &Array[1] u8, off: Array[1] u8) cont k {
        b = &off;
        slot_submit[rx](self.s, w, k, op_write_at(c, array_view(b), 0usize))
    }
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
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
//~ ERROR R-Device @17
//~ UNCHECKED violation borrow-liveness
fn main[rx: Reactor, th: Threads, al: Alloc, sy: Sys]() -> Int {
    let p: Array[1] u8 = array_repeat(0u8, 1);
    let named = byte_put(array_view_mut(&mut p), 0, 102u8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = {
                with ex = Files[rx, th](slots[al](), &d, array_view(&p)) {
                    ex.spawn(|| -> Unit {
                        match ex.openat(ex.waker(), 15) {
                            Ok(fd) => {
                                let b = array_repeat(0u8, 1);
                                let w = ex.write_at(ex.waker(), &fd, &b, array_repeat(0u8, 1)) on_abort { ex.close(ex.waker(), fd); () };
                                ex.close(ex.waker(), fd);
                                event("done")
                            },
                            Err(e) => event("open"),
                        }
                    });
                    ()
                };
                0
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
