// Decision 2560. R-Sys clause 7: a `sys_run_in` waits as an entry of its handler's table, and `slot_cancel_all` on the table ends the wait. The body's `nap` is submitted to the reactor, so the thread that installed the handler owns a device worker when `finally` runs, and `par` branch 0 runs on it: its `accept` is submitted to that worker's ring and waits as a runtime waiter. Branch 1 runs on a thread of its own with no worker: its `accept` is one blocking call that also polls the table's cancel descriptor. Neither `accept` can complete (nothing connects); branch 2 waits 20 ms and requests the cancel, so both answer `None` (value 2). Threaded native runs only: under `--sequential-par` branch 0 would wait for a branch after it.
// The address record (systems.md §27.2) of port `port` of `127.0.0.1`.
fn at(port: u16) -> Array[8] u8 {
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), 127u8, 0u8, 0u8, 1u8]
}
effect Exec {
    once op nap(ns: Int) -> Unit;
}
handler Waits[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once], l: &Fd, n: &Atomic[Int]) for Exec shared strict cross {
    once nap(ns: Int) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_timeout(ns))
    }
    finally {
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
        };
        par[th] i in 0..3 {
            if i < 2 {
                match sys_run_in[sy](self.s, op_accept(self.l, 9223372036854775807)) {
                    Some(r) => match r {
                        Ok(c) => { sys_run[sy](op_close(c)); () },
                        Err(e) => event("accept failed")
                    },
                    None => {
                        let m = fetch_add(self.n, 1, SeqCst);
                        ()
                    }
                }
            } else {
                sys_run[sy](op_timeout(20000000));
                slot_cancel_all[sy](self.s)
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let a = at(8080u16);
    match sys_run[sy](op_listen(array_view(&a), 4, 0)) {
        Ok(l) => {
            let n = atomic(0);
            with ex = Waits[rx, sy, th](slots[al](), &l, &n) {
                ex.nap(1)
            };
            sys_run[sy](op_close(l));
            atomic_load(&n, SeqCst)
        },
        Err(e) => 0 -% e
    }
}
