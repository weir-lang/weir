// corpus.md §5.R.6 A-io-cancel-completion-wins ✅ A cancel request races an in-flight `recv`; a completion prints the data, a `-ECANCELED` unwinds through the recv's guard, and both paths add 1 to `got`

// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op listen(w: Waker, at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    once op send(w: Waker, c: &Fd, b: &Slice u8) -> Result<usize, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    once op recv(w: Waker, c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op stop(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once listen(w: Waker, at: &Slice u8, backlog: Int) cont k { slot_submit[rx](self.s, w, k, op_listen(at, backlog, 0)) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[rx](self.s, w, k, op_connect(at, 9223372036854775807)) }
    once send(w: Waker, c: &Fd, b: &Slice u8) cont k { slot_submit[rx](self.s, w, k, op_send(c, b, 9223372036854775807)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[rx](self.s, w, k, op_accept(l, 9223372036854775807)) }
    once recv(w: Waker, c: &Fd, b: &mut Slice u8) cont k { slot_submit[rx](self.s, w, k, op_recv(c, b, 9223372036854775807)) }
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

// --- case ---
// The `recv` waker `wr` is shared with the canceller. Both outcomes leave `got` at 1: the completion adds the device's value `b` (1), the cancelled path's guard adds 1. The default path is the completion; `EVERY` pins the value on every explored path, both the data and the cancelled ones.
//~ OUTCOME value 1
//~ EVERY value 1
//~ TRACE stop, data
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        let wr = ex.waker();
        ex.spawn(|| -> Unit {
            match ex.listen(ex.waker(), b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4) {
                Ok(l) => {
                    ex.spawn(|| -> Unit {
                        let s = array_repeat(0u8, 1);
                        let ok = byte_put(array_view_mut(&mut s), 0, 1u8);
                        match ex.connect(ex.waker(), b"\x04\x00\x90\x1f\x7f\x00\x00\x01") {
                            Ok(cl) => {
                                let rs = ex.send(ex.waker(), &cl, array_view(&s)) on_abort { ex.close(ex.waker(), cl); () };
                                match rs { Ok(_) => (), Err(_) => () };
                                ex.close(ex.waker(), cl); ()
                            },
                            Err(e) => event("connect")
                        }
                    });
                    let r2 = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), l); () };
                    match r2 {
                        Ok(c) => {
                            let b = array_repeat(0u8, 1);
                            ex.spawn(|| -> Unit { ex.stop(wr); event("stop") });
                            let r3 = ex.recv(wr, &c, array_view_mut(&mut b)) on_abort {
                                let o = fetch_add(&got, 1, SeqCst);
                                ex.close(ex.waker(), c);
                                ex.close(ex.waker(), l); ()
                            };
                            let v = match byte_get(array_view(&b), 0) {
                                Some(x) => { if x == 1u8 { 1 } else { 0 } },
                                None => 0
                            };
                            let o = fetch_add(&got, v, SeqCst);
                            ex.close(ex.waker(), c);
                            ex.close(ex.waker(), l);
                            event("data")
                        },
                        Err(e) => {
                            ex.close(ex.waker(), l);
                            event("accept")
                        }
                    }
                },
                Err(e) => event("listen")
            }
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
