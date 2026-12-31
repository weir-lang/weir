// corpus.md §5.O.8 A-migrate-device-token-portable ✅ As R-migrate-device-token-callee with `s: Sys portable`, which the root's meets
//~ OUTCOME value 3
effect Dev { once op nap() -> Unit; }
handler Yields for Dev strict { once nap() cont k { resume k(()) } }
fn f[s: Sys portable, d: Dev]() -> Unit {
    let a = sys_run[s](op_timeout(1));
    d.nap();
    let b = sys_run[s](op_timeout(1));
    ()
}
fn main[s: Sys]() -> Int {
    with d = Yields {
        f[s, d]()
    };
    3
}
