// corpus.md §5.R.8 A-device-unbuilt-ops ✅ An op no device does yet answers `ENOSYS` (38). An operand outside its domain is `EINVAL` (22) all the same: an address record of no family or cut short, unknown flags
// World: the simulated network and tree.
//~ OUTCOME value 0
//~ TRACE
fn made[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
}
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => 0, Err(e) => e } }
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn main[sy: Sys]() -> Int {
    let four = b"\x04\x00\x90\x1f\x7f\x00\x00\x01";
    let b: Array[24] u8 = array_repeat(0u8, 24);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(count(sys_run[sy](op_resolve(b"localhost", array_view_mut(&mut b)))), 38, "resolve");
            check(made[sy](sys_run[sy](op_listen(four, 4, 2))), 22, "listen flags");
            check(made[sy](sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00", 4, 0))), 22, "listen cut");
            check(made[sy](sys_run[sy](op_listen(b"\x05\x00\x90\x1f\x7f\x00\x00\x01", 4, 0))), 22, "listen family");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
