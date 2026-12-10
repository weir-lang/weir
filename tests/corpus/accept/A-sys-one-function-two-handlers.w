// corpus.md §5.R.6 A-sys-one-function-two-handlers ✅ R-Sys, R-Conform: `work` is one function under a suspending `once` handler and under a `tail` handler that blocks in `sys_run`

effect Pause { once op pause(n: Int) -> Int; }
fn work[p: Pause](n: Int) -> Int { event("work"); p.pause(n) +% 1 }
handler Resume for Pause { once pause(n: Int) cont k { resume k(n +% 9) } }
handler Block[sy: Sys] for Pause {
    tail pause(n: Int) {
        match sys_run[sy](op_listen(0x7f000001u32, 7000u16, n)) {
            Ok(fd) => { sys_run[sy](op_close(fd)); n +% 100 },
            Err(e) => e,
        }
    }
}
fn main[sy: Sys]() -> Int {
    let a = with p = Resume { work[p](1) };
    let b = with q = Block[sy] { work[q](2) };
    a +% b
}
