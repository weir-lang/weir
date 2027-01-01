// corpus.md §5.R.8 A-io-until-submit ✅ R-Device clause 10, §4 device clock: an `op_recv` in flight until 1 ms, beside a sleep of 1 ms after which another task sends it a byte. At the same instant either comes first: the byte (10), or the deadline, which moves nothing, so the byte is the next `op_recv`'s (21). A wait asked to cancel before its deadline is cancelled and not timed out (its guard adds 100), and an `op_accept` beside it times out (`Err(110)`) with the clock at its deadline
// The default device completes the older of two due at once, the wait, and `explore` meets the other. Where it completes the deadline a minute off before the one that asks for the cancel, as it may any two timers, the wait timed out first and its guard adds nothing (1010, 1021).
//~ OUTCOME value 1121
//~ OUTCOMES value 1010 | value 1021 | value 1110 | value 1121
// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    tail op cancel(w: Waker) -> Unit;
    tail op now() -> Int;
    once op sleep(d: Int) -> Unit;
    once op accept(l: &Fd, until: Int) -> Result<Fd, Int>;
    once op recv(w: Waker, c: &Fd, b: &mut Slice u8, until: Int) -> Result<usize, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Evented[rx: Reactor, sy: Sys](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    tail cancel(w: Waker) { slot_cancel[rx](self.s, w) }
    tail now() { sys_run[sy](op_now()) }
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    once accept(l: &Fd, until: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_accept(l, until)) }
    once recv(w: Waker, c: &Fd, b: &mut Slice u8, until: Int) cont k { slot_submit[rx](self.s, w, k, op_recv(c, b, until)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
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
        };
        slot_drop(self.s)
    }
}
fn code(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }

// --- case ---
fn race[rx: Reactor, sy: Sys, al: Alloc](l: &Fd, c: &Fd, s: &Fd, got: &Atomic[Int]) -> Unit {
    let none = 9223372036854775807;
    with ex = Evented[rx, sy](slots[al]()) {
        let t = ex.now() +% 1000000;
        ex.spawn(|| -> Unit {
            let b = array_repeat(0u8, 4);
            let r = code(ex.recv(ex.waker(), s, array_view_mut(&mut b), t));
            if r == 1 {
                let o = fetch_add(got, 10, SeqCst);
                ()
            } else {
                let again = code(ex.recv(ex.waker(), s, array_view_mut(&mut b), none));
                let o = fetch_add(got, 20 +% again, SeqCst);
                ()
            }
        });
        ex.spawn(|| -> Unit {
            ex.sleep(t -% ex.now());
            let n = sys_run[sy](op_send(c, b"x", none));
            ()
        })
    }
}
fn cancelled[rx: Reactor, sy: Sys, al: Alloc](l: &Fd, c: &Fd, got: &Atomic[Int]) -> Unit {
    with ex = Evented[rx, sy](slots[al]()) {
        let w = ex.waker();
        let t = ex.now() +% 1000000;
        ex.spawn(|| -> Unit {
            let b = array_repeat(0u8, 4);
            let r = code(ex.recv(w, c, array_view_mut(&mut b), t +% 60000000000)) on_abort {
                let o = fetch_add(got, 100, SeqCst);
                ()
            };
            if r == 0 -% 110 { () } else { event("it moved") }
        });
        ex.spawn(|| -> Unit {
            match ex.accept(l, t) {
                Ok(f) => { sys_run[sy](op_close(f)); event("accepted") },
                Err(e) => {
                    let o = fetch_add(got, if e == 110 { if ex.now() >= t { 1000 } else { 0 } } else { 0 }, SeqCst);
                    ()
                }
            };
            ex.cancel(w)
        })
    }
}
fn main[rx: Reactor, sy: Sys, al: Alloc]() -> Int {
    let none = 9223372036854775807;
    match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            let at: Array[8] u8 = array_repeat(0u8, 8);
            let n = sys_run[sy](op_sockname(&l, 0, array_view_mut(&mut at)));
            let v = match sys_run[sy](op_connect(array_view(&at), none)) {
                Ok(c) => {
                    let v = match sys_run[sy](op_accept(&l, none)) {
                        Ok(s) => {
                            let got = atomic(0);
                            race[rx, sy, al](&l, &c, &s, &got);
                            cancelled[rx, sy, al](&l, &c, &got);
                            sys_run[sy](op_close(s));
                            atomic_load(&got, SeqCst)
                        },
                        Err(e) => e
                    };
                    sys_run[sy](op_close(c));
                    v
                },
                Err(e) => e
            };
            sys_run[sy](op_close(l));
            v
        },
        Err(e) => e
    }
}
