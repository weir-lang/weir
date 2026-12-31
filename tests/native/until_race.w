// Deadlines against what they race with, on a real device: one thread sends bytes numbered in order
// and connects, some 20 µs apart, and the other receives and accepts until some 20 µs from now, by
// blocking calls and then in flight. Each byte comes once and in order and each connection is
// accepted, however many waits end first: `value 4400`, and `late` in the trace where one did.
effect Net {
    tail op now() -> Int;
    once op recv(c: &Fd, b: &mut Slice u8, until: Int) -> Result<usize, Int>;
    once op accept(l: &Fd, until: Int) -> Result<Fd, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Race[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once], l: &Fd, at: &Slice u8, c: &Fd, d: &Fd, got: &Atomic[Int], late: &Atomic[Int]) for Net shared strict cross {
    tail now() { sys_run[sy](op_now()) }
    once recv(c: &Fd, b: &mut Slice u8, until: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_recv(c, b, until)) }
    once accept(l: &Fd, until: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_accept(l, until)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                sends[sy](self.at, self.d, 0);
                sends[sy](self.at, self.d, 1)
            } else {
                let b = array_repeat(0u8, 1);
                let n = 0;
                loop {
                    if n == 2000 { break } else { () };
                    n = n +% seen(sys_run[sy](op_recv(self.c, array_view_mut(&mut b), soon[sy](n))), &b, n, self.late)
                };
                let m = 0;
                loop {
                    if m == 200 { break } else { () };
                    m = m +% taken[sy](sys_run[sy](op_accept(self.l, soon[sy](m))), self.late)
                };
                let o = fetch_add(self.got, n +% m, SeqCst);
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else if slot_inflight(self.s) > 0 {
                        let r = slot_reap[rx](self.s);
                        ()
                    } else {
                        break
                    }
                }
            }
        };
        slot_drop(self.s)
    }
}
fn soon[sy: Sys](n: Int) -> Int { sys_run[sy](op_now()) +% 8000 +% bit_and(n, 7) *% 4000 }
// 1 for the byte numbered `n`, 0 for a wait that timed out.
fn seen(r: Result<usize, Int>, b: &Array[1] u8, n: Int, late: &Atomic[Int]) -> Int {
    match r {
        Ok(k) => { if load_le<u8>(array_view(b), 0) == wrap<Int, u8>(n) { () } else { event("out of order") }; wrap<usize, Int>(k) },
        Err(e) => { if e == 110 { () } else { event("recv") }; let o = fetch_add(late, 1, SeqCst); 0 }
    }
}
fn taken[sy: Sys](r: Result<Fd, Int>, late: &Atomic[Int]) -> Int {
    match r {
        Ok(f) => { sys_run[sy](op_close(f)); 1 },
        Err(e) => { if e == 110 { () } else { event("accept") }; let o = fetch_add(late, 1, SeqCst); 0 }
    }
}
fn sends[sy: Sys](at: &Slice u8, d: &Fd, round: Int) -> Unit {
    let none = 9223372036854775807;
    let b = array_repeat(0u8, 1);
    for i in 0..2000 {
        store_le<u8>(array_view_mut(&mut b), 0, wrap<Int, u8>(i));
        sys_run[sy](op_timeout(20000));
        let n = sys_run[sy](op_send(d, array_view(&b), none));
        ()
    };
    for i in 0..200 {
        sys_run[sy](op_timeout(20000));
        match sys_run[sy](op_connect(at, none)) {
            Ok(f) => { sys_run[sy](op_close(f)); () },
            Err(e) => event("connect")
        }
    }
}
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let none = 9223372036854775807;
    match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 512, 0)) {
        Ok(l) => {
            let at: Array[8] u8 = array_repeat(0u8, 8);
            let n = sys_run[sy](op_sockname(&l, 0, array_view_mut(&mut at)));
            let v = match sys_run[sy](op_connect(array_view(&at), none)) {
                Ok(c) => {
                    let v = match sys_run[sy](op_accept(&l, none)) {
                        Ok(s) => {
                            let got = atomic(0);
                            let late = atomic(0);
                            with ex = Race[rx, sy, th](slots[al](), &l, array_view(&at), &c, &s, &got, &late) {
                                ex.spawn(|| -> Unit {
                                    let b = array_repeat(0u8, 1);
                                    let n = 0;
                                    loop {
                                        if n == 2000 { break } else { () };
                                        let until = ex.now() +% 8000 +% bit_and(n, 7) *% 4000;
                                        n = n +% seen(ex.recv(&c, array_view_mut(&mut b), until), &b, n, &late)
                                    };
                                    let m = 0;
                                    loop {
                                        if m == 200 { break } else { () };
                                        let until = ex.now() +% 8000 +% bit_and(m, 7) *% 4000;
                                        match ex.accept(&l, until) {
                                            Ok(f) => { sys_run[sy](op_close(f)); m = m +% 1 },
                                            Err(e) => { if e == 110 { () } else { event("accept") }; let o = fetch_add(&late, 1, SeqCst); () }
                                        }
                                    };
                                    let o = fetch_add(&got, n +% m, SeqCst);
                                    ()
                                })
                            };
                            sys_run[sy](op_close(s));
                            if atomic_load(&late, SeqCst) > 0 { event("late") } else { () };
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
