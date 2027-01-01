// corpus.md §5.R.6 A-io-loopback-until ✅ On the root's `Loopback` a deadline is the program's to keep (R-Device clause 11): `slot_timed[lb](self.s)` counts the waits in flight that have one, enabled or not, in submission order, `slot_until_at[lb](self.s, i)` answers the `i`th's as its op was given it, past or not, and `slot_end_at[lb](self.s, i, e)` ends it with `Err(e)`, moving nothing, an enabled one too, whose byte is the next receive's. The device ends none by itself: with nothing enabled `slot_enabled` answers 0 whatever the deadlines, and an index at the count ends nothing
// The loop ends the first timed wait it sees, with 110, once per program: the receive until -5 whose byte is there. The accept until 7 it ends with 4, and the receive with no deadline is none of them.
//~ OUTCOMES value 0
effect Net {
    once op listen(at: &Slice u8) -> Result<Fd, Int>;
    once op connect(at: &Slice u8, until: Int) -> Result<Fd, Int>;
    once op accept(l: &Fd, until: Int) -> Result<Fd, Int>;
    once op recv(c: &Fd, b: &mut Slice u8, until: Int) -> Result<usize, Int>;
    once op send(c: &Fd, b: &Slice u8, until: Int) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler World[lb: Loopback](s: Slots[Unit, once], end: &Atomic[Int]) for Net shared strict cross {
    once listen(at: &Slice u8) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_listen(at, 4, 0)) }
    once connect(at: &Slice u8, until: Int) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_connect(at, until)) }
    once accept(l: &Fd, until: Int) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_accept(l, until)) }
    once recv(c: &Fd, b: &mut Slice u8, until: Int) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_recv(c, b, until)) }
    once send(c: &Fd, b: &Slice u8, until: Int) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_send(c, b, until)) }
    linear close(fd: Fd) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_close(fd)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_timed[lb](self.s);
                let first = slot_until_at[lb](self.s, 0);
                check(slot_until_at[lb](self.s, n), 9223372036854775807, "past the count");
                check(slot_end_at[lb](self.s, n, 5), 0, "ended none");
                if n == 0 {
                    check(slot_reap_at[lb](self.s, 0), 1, "reaped")
                } else if first == 0 -% 5 {
                    check(slot_enabled[lb](self.s), 1, "its byte is there");
                    check(slot_end_at[lb](self.s, 0, 110), 1, "ended")
                } else if first == 7 {
                    check(slot_enabled[lb](self.s), 0, "nothing comes");
                    check(slot_end_at[lb](self.s, 0, 4), 1, "ended the accept")
                } else {
                    check(slot_reap_at[lb](self.s, 0), 1, "reaped in time")
                }
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn code(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn main[lb: Loopback, al: Alloc]() -> Int {
    let none = 9223372036854775807;
    let end = atomic(0);
    let at = b"\x04\x00\x90\x1f\x7f\x00\x00\x01";
    with n = World[lb](slots[al](), &end) {
        match n.listen(at) {
            Ok(l) => {
                serve[n](&l, at, none) on_abort { n.close(l); () };
                n.close(l);
                ()
            },
            Err(e) => event("listen failed")
        }
    };
    atomic_load(&end, SeqCst)
}
fn serve[n: Net](l: &Fd, at: &Slice u8, none: Int) -> Unit {
    match n.accept(l, 7) {
        Ok(f) => { n.close(f); event("accepted nothing") },
        Err(e) => check(e, 4, "accept")
    };
    match n.connect(at, 1000) {
        Ok(c) => {
            let r = n.accept(l, 1000) on_abort { n.close(c); () };
            match r {
                Ok(s) => {
                    talk[n](&c, &s, none) on_abort { n.close(s); n.close(c); () };
                    n.close(s);
                    ()
                },
                Err(e) => event("accept failed")
            };
            n.close(c);
            ()
        },
        Err(e) => event("connect failed")
    }
}
fn talk[n: Net](c: &Fd, s: &Fd, none: Int) -> Unit {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    check(code(n.send(c, b"x", 1000)), 1, "send");
    check(code(n.recv(s, array_view_mut(&mut b), 0 -% 5)), 0 -% 110, "a wait ended with its byte there");
    check(code(n.recv(s, array_view_mut(&mut b), none)), 1, "the byte")
}
