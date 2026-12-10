// corpus.md §5.R.6 A-io-poll-mask-domain ✅ `op_poll` asks for `POLLIN` (1) and `POLLOUT` (4) only: a mask of 0 or with any other bit (here `EPOLLONESHOT`) fails with `EINVAL` (22), and `POLLOUT` alone answers 4 (decision 560)
//~ OUTCOME value 42222
fn code(r: Result<Int, Int>) -> Int {
    match r { Ok(m) => m, Err(e) => e }
}
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(0x7f000001u32, 8080u16, 4)) {
        Ok(l) => match sys_run[sy](op_connect(0x7f000001u32, 8080u16)) {
            Ok(c) => {
                let ok = code(sys_run[sy](op_poll(&c, 4)));
                let none = code(sys_run[sy](op_poll(&c, 0)));
                let oneshot = code(sys_run[sy](op_poll(&c, 1073741828)));
                sys_run[sy](op_close(c));
                sys_run[sy](op_close(l));
                ok *% 10000 +% none *% 100 +% oneshot
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
