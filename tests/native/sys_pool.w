// Decision 394 (1): 128 `par` branches each accept one connection on one listener. Each branch is
// a `par` thread that blocks in `accept` (a `sys_run`) until a client connects; the test's clients
// connect from outside the process. Each branch closes its connection, and `main` returns how many
// accepts succeeded, which is 128. Run with `WEIR_DEVICE=uring` or `epoll`: no thread may need a
// device ring to block in `sys_run` (decision 394). The test replaces the port 18931.
effect Serve {
    tail op serve(l: &Fd) -> Int;
}
handler Accept[th: Threads, sy: Sys](got: Atomic[Int]) for Serve shared strict cross {
    tail serve(l: &Fd) {
        par[th] i in 0..128 {
            match sys_run[sy](op_accept(l)) {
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
    match sys_run[sy](op_listen(0x7f000001u32, 18931u16, 128)) {
        Ok(l) => {
            let n = with p = Accept[th, sy](atomic(0)) { p.serve(&l) };
            sys_run[sy](op_close(l));
            n
        },
        Err(e) => e
    }
}
