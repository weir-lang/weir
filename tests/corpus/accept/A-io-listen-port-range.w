// corpus.md §5.R.6 A-io-listen-port-range ✅ `op_listen` on port 0 binds the lowest free port from 32768, which `op_sockname` reads back, on a loopback address and on `0.0.0.0` (systems.md §27.7, superseding decision 560's `EINVAL`); a port past 65535 is no `u16`
//~ OUTCOME value 101
fn code[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r {
        Ok(fd) => { sys_run[sy](op_close(fd)); 1 },
        Err(e) => e
    }
}
fn main[sy: Sys]() -> Int {
    let a = code[sy](sys_run[sy](op_listen(0x7f000001u32, 0u16, 4)));
    let b = code[sy](sys_run[sy](op_listen(0u32, 0u16, 4)));
    a *% 100 +% b
}
