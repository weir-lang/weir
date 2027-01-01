// corpus.md §5.R.6 A-io-loan-clause-local ✅ A clause lends the device a local copy of its borrow parameter: the copy's origins reach only the perform site, which `k` holds until the completion, so the write and the read back see one buffer
// R-Device clause 3 judges a borrow operand's origins, not its name: `let b2 = b` points where `b` does (decision 2120; this was R-io-loan-clause-local, rejected for the name alone, with no monitor behind it).

// --- shared setup ---
effect Dev {
    tail op waker() -> Waker;
    once op openat(w: Waker, flags: Int) -> Result<Fd, Int>;
    once op write_at(w: Waker, c: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    once op read_at(w: Waker, c: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Files[rx: Reactor, th: Threads](s: Slots[Unit, once], d: &Fd, p: &Slice u8) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once openat(w: Waker, flags: Int) cont k { slot_submit[rx](self.s, w, k, op_openat(self.d, self.p, flags, 0o644)) }
    once write_at(w: Waker, c: &Fd, b: &Slice u8, off: usize) cont k {
        let b2 = b;
        slot_submit[rx](self.s, w, k, op_write_at(c, b2, off))
    }
    once read_at(w: Waker, c: &Fd, b: &mut Slice u8, off: usize) cont k {
        let b2 = b;
        slot_submit[rx](self.s, w, k, op_read_at(c, b2, off))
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
//~ EVERY value 0
//~ TRACE seven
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
                                let out = array_repeat(0u8, 1);
                                let ok = byte_put(array_view_mut(&mut out), 0, 7u8);
                                let w = ex.write_at(ex.waker(), &fd, array_view(&out), 0usize) on_abort { ex.close(ex.waker(), fd); () };
                                let back = array_repeat(0u8, 1);
                                let r = ex.read_at(ex.waker(), &fd, array_view_mut(&mut back), 0usize) on_abort { ex.close(ex.waker(), fd); () };
                                ex.close(ex.waker(), fd);
                                match byte_get(array_view(&back), 0) {
                                    Some(x) => { if x == 7u8 { event("seven") } else { event("other") } },
                                    None => event("none"),
                                }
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
