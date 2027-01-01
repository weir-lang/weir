// corpus.md §5.K.196 A-mut-gate-slot-kill-other-label-inflight ✅ R-Device clause 14 on the root's `Loopback`: ending label 7 asks to cancel only the ops in flight under it, so the label-0 server's `accept`, in flight when the body ends label 7, completes once the body connects (adds 1): 1, one outcome
// (kills `src/interp/slots.rs:394:55: replace == with != in M<'a, 'p, 't>::slot_op`, as of 84896eb4 (line 401 since), under which the `accept` was asked to cancel, and, no connection having reached it yet, was cancelled, its guard adding 100)
// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op enter(l: Int) -> Int;
    tail op end(back: Int, l: Int) -> Unit;
    once op listen(w: Waker, at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Sim[lb: Loopback](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { if slot_killed(self.s) { cancel k } else { slot_park(self.s, w, k) } }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    tail enter(l: Int) { slot_label(self.s, l) }
    tail end(back: Int, l: Int) {
        let mine = slot_label(self.s, back);
        slot_kill[lb](self.s, l)
    }
    once listen(w: Waker, at: &Slice u8, backlog: Int) cont k { slot_submit[lb](self.s, w, k, op_listen(at, backlog, 0)) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_connect(at, 9223372036854775807)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[lb](self.s, w, k, op_accept(l, 9223372036854775807)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                if slot_killed(self.s) { cancel k } else { resume k(()) };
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
//~ OUTCOMES value 1
fn main[lb: Loopback, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Sim[lb](slots[al]()) {
        let w = ex.waker();
        ex.spawn(|| -> Unit {
            match ex.listen(ex.waker(), b"\x04\x00\x3d\x48\x7f\x00\x00\x01", 4) {
                Ok(l) => {
                    ex.wake(w);
                    let r = ex.accept(ex.waker(), &l) on_abort {
                        let o = fetch_add(&got, 100, SeqCst);
                        ex.close(ex.waker(), l); ()
                    };
                    match r {
                        Ok(c) => { let o = fetch_add(&got, 1, SeqCst); ex.close(ex.waker(), c); () },
                        Err(e) => ()
                    };
                    ex.close(ex.waker(), l); ()
                },
                Err(e) => ()
            }
        });
        ex.park(w);
        let old = ex.enter(7);
        ex.end(old, 7);
        match ex.connect(ex.waker(), b"\x04\x00\x3d\x48\x7f\x00\x00\x01") {
            Ok(cl) => { ex.close(ex.waker(), cl); () },
            Err(e) => ()
        }
    };
    atomic_load(&got, SeqCst)
}
