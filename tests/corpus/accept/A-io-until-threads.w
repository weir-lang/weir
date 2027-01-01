// corpus.md §5.R.8 A-io-until-threads ✅ R-Device clause 10, R-Sys clause 7: a deadline of a blocking call is on the device's one clock, as a sleep on another thread is. A `sys_run` receive until 2 ms and a sibling that sends at 2 ms meet at that instant, so either comes first, and the byte is this receive's (1) or the next one's (2); a `sys_run_in` receive until 1 ms, before the byte, times out (10) while its siblings wait, and one in a table whose cancel is requested answers `None` (100), its deadline a minute off or not
// Where the device fires the deadline a minute off first, the last receive ends by that (200) and not by the cancel.
//~ OUTCOME value 112
//~ OUTCOMES value 111 | value 112 | value 211 | value 212
effect Nop {
    tail op nop() -> Unit;
}
handler Threads2[sy: Sys, th: Threads](s: Slots[Unit, once], u: Slots[Unit, once], c: &Fd, d: &Fd, got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        let none = 9223372036854775807;
        let t = sys_run[sy](op_now());
        par[th] i in 0..2 {
            let b = array_repeat(0u8, 4);
            if i == 0 {
                match sys_run_in[sy](self.s, op_recv(self.c, array_view_mut(&mut b), t +% 1000000)) {
                    Some(r) => match r {
                        // The device fired the sibling's sleep first.
                        Ok(n) => tally(self.got, 11),
                        Err(e) => {
                            tally(self.got, if e == 110 { 10 } else { 0 });
                            match sys_run[sy](op_recv(self.c, array_view_mut(&mut b), t +% 2000000)) {
                                Ok(n) => tally(self.got, wrap<usize, Int>(n)),
                                Err(e) => match sys_run[sy](op_recv(self.c, array_view_mut(&mut b), none)) {
                                    Ok(n) => tally(self.got, 2 *% wrap<usize, Int>(n)),
                                    Err(e) => event("lost")
                                }
                            }
                        }
                    },
                    None => event("cancelled")
                };
                slot_cancel_all[sy](self.u)
            } else {
                sys_run[sy](op_timeout(t +% 2000000 -% sys_run[sy](op_now())));
                let n = sys_run[sy](op_send(self.d, b"x", none));
                match sys_run_in[sy](self.u, op_recv(self.d, array_view_mut(&mut b), t +% 60000000000)) {
                    Some(r) => tally(self.got, 200),
                    None => tally(self.got, 100)
                }
            }
        };
        slot_drop(self.s);
        slot_drop(self.u)
    }
}
fn tally(got: &Atomic[Int], n: Int) -> Unit { let o = fetch_add(got, n, SeqCst); () }
fn main[sy: Sys, th: Threads, al: Alloc]() -> Int {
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
                            with ex = Threads2[sy, th](slots[al](), slots[al](), &c, &s, &got) { ex.nop() };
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
