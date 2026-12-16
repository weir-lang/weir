// corpus.md §5.R.6 A-io-recv-loan ✅ A task `recv`s into a frame-local `let b = 0` through `&mut b`; the device's write is the value on every path

// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op listen(w: Waker, port: u16, backlog: Int) -> Result<Fd, Int>;
    once op connect(w: Waker, port: u16) -> Result<Fd, Int>;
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
    once listen(w: Waker, port: u16, backlog: Int) cont k { slot_submit[rx](self.s, w, k, op_listen(0x7f000001u32, port, backlog)) }
    once connect(w: Waker, port: u16) cont k { slot_submit[rx](self.s, w, k, op_connect(0x7f000001u32, port)) }
    once send(w: Waker, c: &Fd, b: &Slice u8) cont k { slot_submit[rx](self.s, w, k, op_send(c, b)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[rx](self.s, w, k, op_accept(l)) }
    once recv(w: Waker, c: &Fd, b: &mut Slice u8) cont k { slot_submit[rx](self.s, w, k, op_recv(c, b)) }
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
// The task opens a listener, accepts a connection and receives into `b`; the device writes 1 (the first completed recv on `c`) on every path. Trace: none pinned.
//~ OUTCOME value 1
//~ EVERY value 1
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let b = array_repeat(0u8, 1);
            let w0 = ex.waker();
            match ex.listen(w0, 8080, 4) {
                Ok(l) => {
                    ex.spawn(|| -> Unit {
                        let s = array_repeat(0u8, 1);
                        let ok = byte_put(array_view_mut(&mut s), 0, 1u8);
                        match ex.connect(ex.waker(), 8080) {
                            Ok(cl) => {
                                let rs = ex.send(ex.waker(), &cl, array_view(&s)) on_abort { ex.close(ex.waker(), cl); () };
                                match rs { Ok(_) => (), Err(_) => () };
                                ex.close(ex.waker(), cl); ()
                            },
                            Err(e) => event("connect")
                        }
                    });
                    let w1 = ex.waker();
                    let r2 = ex.accept(w1, &l) on_abort { ex.close(ex.waker(), l); () };
                    match r2 {
                        Ok(c) => {
                            let w2 = ex.waker();
                            let r3 = ex.recv(w2, &c, array_view_mut(&mut b)) on_abort { ex.close(ex.waker(), c); ex.close(ex.waker(), l); () };
                            ex.close(ex.waker(), c);
                            ex.close(ex.waker(), l);
                            let v = match byte_get(array_view(&b), 0) {
                                Some(x) => { if x == 1u8 { 1 } else { 0 } },
                                None => 0
                            };
                            let o = atomic_store(&got, v, SeqCst);
                            event("recv")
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
