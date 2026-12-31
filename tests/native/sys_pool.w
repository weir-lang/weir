// Decision 394 (1): 128 `par` branches each accept one connection on one listener. Each branch is
// a `par` thread that blocks in `accept` (a `sys_run`) until a client connects; the test's clients
// connect from outside the process. Each branch closes its connection, and `main` returns how many
// accepts succeeded, which is 128. Run with `WEIR_DEVICE=uring` or `epoll`: no thread may need a
// device ring to block in `sys_run` (decision 394). The test replaces the port 18931.
// The address record (systems.md §27.2) of port `port` of `127.0.0.1`.
fn at(port: u16) -> Array[8] u8 {
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), 127u8, 0u8, 0u8, 1u8]
}
effect Serve {
    tail op serve(l: &Fd) -> Int;
}
handler Accept[th: Threads, sy: Sys](got: Atomic[Int]) for Serve shared strict cross {
    tail serve(l: &Fd) {
        par[th] i in 0..128 {
            match sys_run[sy](op_accept(l, 9223372036854775807)) {
                Ok(c) => {
                    let _ = fetch_add(&self.got, 1, SeqCst);
                    sys_run[sy](op_close(c));
                    ()
                },
                Err(_) => ()
            }
        };
        atomic_load(&self.got, SeqCst)
    }
}
fn main[sy: Sys, th: Threads]() -> Int {
    let a = at(18931u16);
    match sys_run[sy](op_listen(array_view(&a), 128, 0)) {
        Ok(l) => {
            let n = with p = Accept[th, sy](atomic(0)) { p.serve(&l) };
            sys_run[sy](op_close(l));
            n
        },
        Err(e) => e
    }
}
