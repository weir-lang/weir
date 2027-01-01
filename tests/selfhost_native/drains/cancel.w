// A branch that finds no op enabled cancels all while the other still runs the client: the accept ends cancelled, or, where no
// cancel reaches it, waits for ever for the connect that was.
effect Net { tail op waker() -> Waker; once op nap(w: Waker) -> Unit; once op listen(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>; once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Ex[lb: Loopback, th: Threads](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker) cont k { slot_submit[lb](self.s, w, k, op_timeout(0)) }
    once listen(w: Waker, at: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_listen(at, 1, 0)) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_connect(at, 9223372036854775807)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[lb](self.s, w, k, op_accept(l, 9223372036854775807)) }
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
                    if slot_enabled[lb](self.s) == 0 { slot_cancel_all[lb](self.s) } else { () };
                    let r = slot_reap[lb](self.s);
                    ()
                } else {
                    break
                }
            };
        };
        slot_drop(self.s)
    }
}
fn main[lb: Loopback, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Ex[lb, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            match ex.listen(ex.waker(), b"\x04\x00\x0b\x48\x7f\x00\x00\x01") {
                Ok(l) => {
                    ex.spawn(|| -> Unit {
                        ex.nap(ex.waker());
                        match ex.connect(ex.waker(), b"\x04\x00\x0b\x48\x7f\x00\x00\x01") { Ok(d) => { ex.close(ex.waker(), d); () }, Err(e) => () }
                    });
                    let r = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), l); () };
                    match r { Ok(c) => { atomic_store(&got, 1, SeqCst); ex.close(ex.waker(), c); () }, Err(e) => () };
                    ex.close(ex.waker(), l);
                    ()
                },
                Err(e) => ()
            }
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
