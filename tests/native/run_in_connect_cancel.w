// Decision 3994. R-Sys clause 7 on a real backend: `par` branch 1 runs on a thread with no device worker, so its `sys_run_in(op_connect)` is one blocking call that polls the table's cancel descriptor; branch 0 requests the cancel 2 ms later. The listener's backlog of 1 fills with the first connects, which the program never accepts, so every later connect stays in progress (the kernel drops its SYN) until the cancel ends it. Each round is a fresh table. A cancelled connect must close the socket it made: run under `RLIMIT_NOFILE` 32, 40 leaked sockets fail a later connect with `EMFILE`. `main` returns the connects that failed times 1000 plus the cancelled ones.
// The address record (systems.md §27.2) of port `port` of `127.0.0.1`.
fn at(port: u16) -> Array[8] u8 {
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), 127u8, 0u8, 0u8, 1u8]
}
effect Nop {
    tail op nop() -> Unit;
}
handler Round[sy: Sys, th: Threads](s: Slots[Unit, once], failed: &Atomic[Int], cancelled: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                sys_run[sy](op_timeout(2000000));
                slot_cancel_all[sy](self.s)
            } else {
                let a = at(8080u16);
                match sys_run_in[sy](self.s, op_connect(array_view(&a), 9223372036854775807)) {
                    Some(r) => match r {
                        Ok(c) => { sys_run[sy](op_close(c)); () },
                        Err(e) => { let _ = fetch_add(self.failed, 1, SeqCst); () }
                    },
                    None => { let _ = fetch_add(self.cancelled, 1, SeqCst); () }
                }
            }
        };
        slot_drop(self.s)
    }
}
fn main[sy: Sys, th: Threads, al: Alloc]() -> Int {
    let a = at(8080u16);
    match sys_run[sy](op_listen(array_view(&a), 1, 0)) {
        Ok(l) => {
            let failed = atomic(0);
            let cancelled = atomic(0);
            let done = atomic(0);
            loop {
                let j = fetch_add(&done, 1, SeqCst);
                if j < 40 {
                    with ex = Round[sy, th](slots[al](), &failed, &cancelled) { ex.nop() }
                } else {
                    break
                }
            };
            sys_run[sy](op_close(l));
            atomic_load(&failed, SeqCst) *% 1000 +% atomic_load(&cancelled, SeqCst)
        },
        Err(e) => 0 -% e
    }
}
