// corpus.md §5.R.8 A-io-listen-domain ✅ `op_listen` of unknown flags, of an address record of no family or of one cut short is `EINVAL` (22), and no socket is made
//~ OUTCOME value 0
//~ TRACE
fn made[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
}
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn main[sy: Sys]() -> Int {
    let four = b"\x04\x00\x90\x1f\x7f\x00\x00\x01";
    check(made[sy](sys_run[sy](op_listen(four, 4, 2))), 22, "listen flags");
    check(made[sy](sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00", 4, 0))), 22, "listen cut");
    check(made[sy](sys_run[sy](op_listen(b"\x05\x00\x90\x1f\x7f\x00\x00\x01", 4, 0))), 22, "listen family");
    0
}
