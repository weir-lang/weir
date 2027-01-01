// corpus.md §5.R.6 A-io-sys-run-in-timer-waits ✅ R-Sys clause 7, §4 device clock: a thread that sleeps in a loop (`sys_run_in` of a positive `op_timeout`) waits while another thread can run, so the echo its siblings exchange over loopback completes and the client's cancel request ends the ticker's sleep; before decision 5394 the ticker's sleeps completed at once and starved its siblings, `inconclusive (fuel limit exhausted)`. Every path ends `value 7`, the ones where `device` fires a sleep before the others run included
// The ticker is branch 0, which runs first: its sleeps hand the threads over to the echo, whose
// client then cancels the ticker's wait.
//~ OUTCOME value 7
//~ EVERY value 7
effect Nop {
    tail op nop() -> Unit;
}
handler Echo[sy: Sys, th: Threads](s: Slots[Unit, once], l: &Fd, got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..3 {
            if i == 0 {
                loop {
                    match sys_run_in[sy](self.s, op_timeout(10000000)) {
                        Some(u) => (),
                        None => break
                    }
                }
            } else if i == 1 {
                match sys_run_in[sy](self.s, op_accept(self.l, 9223372036854775807)) {
                    Some(r) => match r {
                        Ok(sv) => {
                            let b = array_repeat(0u8, 1);
                            match sys_run_in[sy](self.s, op_recv(&sv, array_view_mut(&mut b), 9223372036854775807)) {
                                Some(n) => { let m = sys_run_in[sy](self.s, op_send(&sv, array_view(&b), 9223372036854775807)); () },
                                None => ()
                            };
                            sys_run[sy](op_close(sv));
                            ()
                        },
                        Err(e) => ()
                    },
                    None => ()
                }
            } else {
                match sys_run_in[sy](self.s, op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
                    Some(r) => match r {
                        Ok(cl) => {
                            let out = array_repeat(0u8, 1);
                            let ok = byte_put(array_view_mut(&mut out), 0, 7u8);
                            let echo = array_repeat(0u8, 1);
                            match sys_run_in[sy](self.s, op_send(&cl, array_view(&out), 9223372036854775807)) {
                                Some(n) => match sys_run_in[sy](self.s, op_recv(&cl, array_view_mut(&mut echo), 9223372036854775807)) {
                                    Some(m) => match byte_get(array_view(&echo), 0) {
                                        Some(x) => { if x == 7u8 { let o = fetch_add(self.got, 7, SeqCst); () } else { () } },
                                        None => ()
                                    },
                                    None => ()
                                },
                                None => ()
                            };
                            sys_run[sy](op_close(cl));
                            ()
                        },
                        Err(e) => ()
                    },
                    None => ()
                };
                slot_cancel_all[sy](self.s)
            }
        };
        slot_drop(self.s)
    }
}
fn main[sy: Sys, th: Threads, al: Alloc]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            let got = atomic(0);
            with ex = Echo[sy, th](slots[al](), &l, &got) { ex.nop() };
            sys_run[sy](op_close(l));
            atomic_load(&got, SeqCst)
        },
        Err(e) => 0 -% e
    }
}
