// Decision 11700: a cancel queued for a key whose op then completes dies with the key. `main`
// first naps once through `Solo` on its own thread, whose device worker that attaches and keeps,
// so that it waits in its executor loops napping, counted a sleeper. Each of `rounds()` rounds
// then makes a connected pair of sockets and runs a fresh two-worker executor whose branch 0 (the
// main thread) first sleeps 1 ms, so branch 1 takes task A. A time-parks a key of its own for
// 3 ms, then spawns B, which is handed to branch 0, asleep by then, and C, then time-parks key `w`
// for `dd()` ns on branch 1's worker. B time-parks its own key for `dd()` plus or minus 33 us,
// then wakes `w` from branch 0's worker, racing the park's timer; C sleeps 2 ms and sends one
// byte. A then polls the other socket for that byte, on its worker's next free key, which is the
// park's: a cancel of the park queued between the owner's drain of its cancels and its apply of
// the park's completion stayed listed and cut that poll short with `Err(ECANCELED)`. `main`
// answers the polls that ended `Err(125)` times 10^9, the other failed polls times 10^6, plus the
// wakes that answered `true`.
effect Tasks {
    tail op waker() -> Waker;
    once op park(w: Waker, d: Int) -> Bool;
    once op sleep(d: Int) -> Unit;
    once op poll(c: &Fd, m: Int) -> Result<Int, Int>;
    once op send(c: &Fd, b: &Slice u8) -> Result<usize, Int>;
    tail op wake(w: Waker) -> Bool;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
effect Warm {
    once op nap(d: Int) -> Unit;
}
handler Solo[rx: Reactor](s: Slots[Unit, once]) for Warm shared strict cross {
    once nap(d: Int) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_timeout(d));
        ()
    }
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
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    once sleep(d: Int) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_timeout(d));
        ()
    }
    once poll(c: &Fd, m: Int) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_poll(c, m, 9223372036854775807));
        ()
    }
    once send(c: &Fd, b: &Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_send(c, b, 9223372036854775807));
        ()
    }
    tail wake(w: Waker) { slot_wake(self.s, w) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                sys_run[sy](op_timeout(1000000));
                ()
            } else {
                ()
            };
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
fn rounds() -> Int { 200 }
fn dd() -> Int { 300000 }
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc, p: Panic]() -> Int {
    let r: Array[8] u8 = array_repeat(0u8, 8);
    let n = 0;
    let bad = 0;
    let other = 0;
    let woke = 0;
    with wm = Solo[rx](slots[al]()) {
        wm.nap(1000)
    };
    loop {
        if n == rounds() { break } else { () };
        sys_run[sy](op_getrandom(array_view_mut(&mut r)));
        let jit = bit_and(wrap<u64, Int>(load_le<u64>[p](array_view(&r), 0usize)), 65535) -% 32768;
        let res = atomic(0);
        let wt = atomic(0);
        match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4, 0)) {
            Ok(l) => {
                let rec: Array[8] u8 = array_repeat(0u8, 8);
                // The listener's own record is the address the connect takes.
                let _ = sys_run[sy](op_sockname(&l, 0, array_view_mut(&mut rec)));
                match sys_run[sy](op_connect(array_view(&rec), 9223372036854775807)) {
                    Ok(c) => {
                        match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                            Ok(sv) => {
                                with ex = Pool[rx, sy, th](slots[al]()) {
                                    let w = ex.waker();
                                    ex.spawn(|| -> Unit {
                                        let nap = ex.park(ex.waker(), 3000000);
                                        ex.spawn(|| -> Unit {
                                            let s = ex.park(ex.waker(), dd() +% jit);
                                            let b = ex.wake(w);
                                            atomic_store(&wt, if b { 1 } else { 0 }, SeqCst)
                                        });
                                        ex.spawn(|| -> Unit {
                                            ex.sleep(2000000);
                                            let one: Array[1] u8 = array_repeat(0u8, 1);
                                            let sent = ex.send(&c, array_view(&one));
                                            ()
                                        });
                                        let q = ex.park(w, dd());
                                        let got = ex.poll(&sv, 1);
                                        atomic_store(&res, match got {
                                            Ok(m) => 0,
                                            Err(e) => if e == 125 { 1 } else { 1000 }
                                        }, SeqCst)
                                    });
                                    ()
                                };
                                sys_run[sy](op_close(sv));
                                ()
                            },
                            Err(e) => ()
                        };
                        sys_run[sy](op_close(c));
                        ()
                    },
                    Err(e) => ()
                };
                sys_run[sy](op_close(l));
                ()
            },
            Err(e) => ()
        };
        let c = atomic_load(&res, SeqCst);
        if c == 1 { bad = bad +% 1 } else if c > 1 { other = other +% 1 } else { () };
        woke = woke +% atomic_load(&wt, SeqCst);
        n = n +% 1
    };
    bad *% 1000000000 +% other *% 1000000 +% woke
}
