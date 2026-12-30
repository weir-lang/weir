// Decision 3994. R-Sys × R-Device × R-Par: `par` branch 0 drives the handler's continuation table, where a pinger task sends each ping as a table entry (`slot_submit[rx]`: a listed entry on the simulated device, whose send is done by `slot_reap`) and waits for the pong in `sys_run`; branch 1 waits for each ping in `sys_run(op_recv)` and answers it in `sys_run`. Branch 1 blocks in its `recv` while branch 0 reaps the ping, so the reap's device access must wake it; before the fix it woke only reapers, and the threaded native run hung where every interpreter path ends `value 8`.
effect Pp {
    linear op ping(b: &Slice u8) -> Result<usize, Int>;
    tail op ping_wait(b: &mut Slice u8) -> Result<usize, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Duo[sy: Sys, rx: Reactor, th: Threads](s: Slots[Unit, once], c: &Fd, sv: &Fd, got: &Atomic[Int]) for Pp shared strict cross {
    linear ping(b: &Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_send(self.c, b, 9223372036854775807));
        ()
    }
    tail ping_wait(b: &mut Slice u8) { sys_run[sy](op_recv(self.c, b, 9223372036854775807)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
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
            } else {
                let inb = array_repeat(0u8, 1);
                let seen = atomic(0);
                loop {
                    let j = fetch_add(&seen, 1, SeqCst);
                    if j < rounds() {
                        let _ = sys_run[sy](op_recv(self.sv, array_view_mut(&mut inb), 9223372036854775807));
                        match byte_get(array_view(&inb), 0) { Some(x) => { if x == 7u8 { let _ = fetch_add(self.got, 1, SeqCst); () } else { () } }, None => () };
                        let _ = sys_run[sy](op_send(self.sv, array_view(&inb), 9223372036854775807));
                    } else {
                        break
                    }
                }
            }
        };
        slot_drop(self.s)
    }
}
fn rounds() -> Int { 8 }
fn exchange[sy: Sys, rx: Reactor, th: Threads, al: Alloc](c: &Fd, sv: &Fd) -> Int {
    let got = atomic(0);
    with ex = Duo[sy, rx, th](slots[al](), c, sv, &got) {
        ex.spawn(|| -> Unit {
            let out = array_repeat(0u8, 1);
            let _ = byte_put(array_view_mut(&mut out), 0, 7u8);
            let back = array_repeat(0u8, 1);
            let sent = atomic(0);
            loop {
                let j = fetch_add(&sent, 1, SeqCst);
                if j < rounds() {
                    let _ = ex.ping(array_view(&out));
                    let _ = ex.ping_wait(array_view_mut(&mut back));
                } else {
                    break
                }
            }
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
fn main[sy: Sys, rx: Reactor, th: Threads, al: Alloc]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            let r = match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
                Ok(c) => {
                    let r = match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                        Ok(sv) => {
                            let n = exchange[sy, rx, th, al](&c, &sv);
                            sys_run[sy](op_close(sv));
                            n
                        },
                        Err(e) => 0 -% e
                    };
                    sys_run[sy](op_close(c));
                    r
                },
                Err(e) => 0 -% e
            };
            sys_run[sy](op_close(l));
            r
        },
        Err(e) => 0 -% e
    }
}
