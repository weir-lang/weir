// corpus.md §5.R.6 A-sys-realtime-sim ✅ R-Sys clause 2: `sys_run[sy](op_realtime())` reads the device's wall clock, an `Int` of nanoseconds since 1970; the simulated one is the epoch, 1 000 000 000 s (2001-09-09T01:46:40Z), plus the device clock, so a completed `op_timeout(5)` moves it by 5, a negative one by none, and it stays the epoch apart from `op_now()`
// The value is the last reading less `op_now()`'s: the epoch in nanoseconds.
//~ OUTCOME value 1000000000000000000
//~ TRACE epoch, moved by the timeout, not by a negative one
fn check(ok: Bool, what: Str) -> Unit {
    if ok { event(what) } else { event("wrong") }
}
fn main[sy: Sys]() -> Int {
    let w0 = sys_run[sy](op_realtime());
    check(w0 == 1000000000000000000, "epoch");
    sys_run[sy](op_timeout(5));
    let w1 = sys_run[sy](op_realtime());
    check(w1 -% w0 == 5, "moved by the timeout");
    sys_run[sy](op_timeout(0 -% 3));
    check(sys_run[sy](op_realtime()) == w1, "not by a negative one");
    w1 -% sys_run[sy](op_now())
}
