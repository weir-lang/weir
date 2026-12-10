// corpus.md §5.R.6 A-sys-now-timeouts ✅ R-Sys clause 2: `sys_run[sy](op_now())` reads the device's clock, an `Int` of nanoseconds; the simulated device's starts at 0 and each completed `op_timeout` advances it by its delay, a non-positive one by none, so the reads are 0, 5 and 5
// The reads in decimal places: 0, then 5, then 5 after a negative timeout.
//~ OUTCOMES value 505
fn main[sy: Sys]() -> Int {
    let t0 = sys_run[sy](op_now());
    sys_run[sy](op_timeout(5));
    let t1 = sys_run[sy](op_now());
    sys_run[sy](op_timeout(0 -% 3));
    let t2 = sys_run[sy](op_now());
    t0 *% 10000 +% t1 *% 100 +% t2
}
