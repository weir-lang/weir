// Decision 1764: one continuation table holds `Reactor` ops (real timers on a worker's ring) and
// `Loopback` ops (timers and sockets on the simulated network), each completed by its own device.
// A napper and a snoozer each add their weight; an acceptor listens on the simulated network and
// spawns a connector, which naps on the real device before it connects, so the reapers wait on a
// real timer while a `Loopback` accept sits in flight, not yet enabled; the accepted connection
// adds the acceptor's weight. Two `par` workers reap with `slot_reap[rx]`; `main` returns 1011 on
// every backend, threaded or under `--sequential-par`.
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    once op snooze(w: Waker, ns: Int) -> Unit;
    once op listen(w: Waker, at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Mixed[rx: Reactor, lb: Loopback, th: Threads](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    once snooze(w: Waker, ns: Int) cont k { slot_submit[lb](self.s, w, k, op_timeout(ns)) }
    once listen(w: Waker, at: &Slice u8, backlog: Int) cont k { slot_submit[lb](self.s, w, k, op_listen(at, backlog, 0)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[lb](self.s, w, k, op_accept(l, 9223372036854775807)) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_connect(at, 9223372036854775807)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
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
fn main[rx: Reactor, lb: Loopback, th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with ex = Mixed[rx, lb, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 1000000);
            let o = fetch_add(&out, 1, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.snooze(ex.waker(), 1);
            let o = fetch_add(&out, 10, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            match ex.listen(ex.waker(), b"\x04\x00\x07\x00\x7f\x00\x00\x01", 1) {
                Ok(l) => {
                    ex.spawn(|| -> Unit {
                        ex.nap(ex.waker(), 1000000);
                        match ex.connect(ex.waker(), b"\x04\x00\x07\x00\x7f\x00\x00\x01") {
                            Ok(c) => { ex.close(ex.waker(), c); () },
                            Err(e) => (),
                        }
                    });
                    let ra = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), l); () };
                    match ra {
                        Ok(c) => {
                            ex.close(ex.waker(), c);
                            ex.close(ex.waker(), l);
                            let o = fetch_add(&out, 1000, SeqCst);
                            ()
                        },
                        Err(e) => { ex.close(ex.waker(), l); () },
                    }
                },
                Err(e) => (),
            }
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
