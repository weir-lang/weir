// corpus.md §5.R.6 A-io-loopback-cancel-completion-first ✅ On the root's `Loopback` a cancel request races nothing: an enabled `recv` asked to cancel completes with its data, and an `accept` no connection reaches is cancelled, its guard running; one outcome, 11, with no `device-cancel` choice, where A-io-cancel-completion-wins's `Reactor` has both paths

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
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Sim[lb: Loopback](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once listen(w: Waker, at: &Slice u8, backlog: Int) cont k { slot_submit[lb](self.s, w, k, op_listen(at, backlog, 0)) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_connect(at, 9223372036854775807)) }
    once send(w: Waker, c: &Fd, b: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_send(c, b, 9223372036854775807)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[lb](self.s, w, k, op_accept(l, 9223372036854775807)) }
    once recv(w: Waker, c: &Fd, b: &mut Slice u8) cont k { slot_submit[lb](self.s, w, k, op_recv(c, b, 9223372036854775807)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
    tail stop(w: Waker) { slot_cancel[lb](self.s, w) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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

// --- case ---
// The client's byte arrives before the `recv` is reaped, so the `recv`, asked to cancel, completes with it (adds 1; a cancel would add 100 and skip the rest); the second `accept`, which no connection reaches, is cancelled and its guard adds 10. The same program over `Reactor` explores 18 paths to `value 11` and `value 100`.
//~ OUTCOMES value 11
//~ TRACE stop recv, data, stop accept, cancelled
fn main[lb: Loopback, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Sim[lb](slots[al]()) {
        let wr = ex.waker();
        let wa = ex.waker();
        ex.spawn(|| -> Unit {
            match ex.listen(ex.waker(), b"\x04\x00\x3b\x48\x7f\x00\x00\x01", 4) {
                Ok(l) => {
                    ex.spawn(|| -> Unit {
                        let s = array_repeat(0u8, 1);
                        let ok = byte_put(array_view_mut(&mut s), 0, 1u8);
                        match ex.connect(ex.waker(), b"\x04\x00\x3b\x48\x7f\x00\x00\x01") {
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
                            ex.spawn(|| -> Unit { ex.stop(wr); event("stop recv") });
                            let r3 = ex.recv(wr, &c, array_view_mut(&mut b)) on_abort {
                                let o = fetch_add(&got, 100, SeqCst);
                                ex.close(ex.waker(), c);
                                ex.close(ex.waker(), l); ()
                            };
                            let v = match byte_get(array_view(&b), 0) {
                                Some(x) => { if x == 1u8 { 1 } else { 0 } },
                                None => 0
                            };
                            let o = fetch_add(&got, v, SeqCst);
                            ex.close(ex.waker(), c);
                            event("data");
                            ex.spawn(|| -> Unit { ex.stop(wa); event("stop accept") });
                            let r4 = ex.accept(wa, &l) on_abort {
                                let o = fetch_add(&got, 10, SeqCst);
                                ex.close(ex.waker(), l);
                                event("cancelled")
                            };
                            match r4 {
                                Ok(c2) => { ex.close(ex.waker(), c2); () },
                                Err(e) => ()
                            };
                            ex.close(ex.waker(), l); ()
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
