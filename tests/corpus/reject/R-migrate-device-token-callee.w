// corpus.md §5.O.8 R-migrate-device-token-callee ❌ R-Bound: `f` holds a `Sys` capability across `d.nap()` and its bound does not say `portable`, so `f` infers `any` for `d`, which the `strict` handler supplied does not satisfy
//~ ERROR R-Bound @13
effect Dev { once op nap() -> Unit; }
handler Yields for Dev strict { once nap() cont k { resume k(()) } }
fn f[s: Sys, d: Dev]() -> Unit {
    let a = sys_run[s](op_timeout(1));
    d.nap();
    let b = sys_run[s](op_timeout(1));
    ()
}
fn main[s: Sys]() -> Int {
    with d = Yields {
        f[s, d]()
    };
    0
}
