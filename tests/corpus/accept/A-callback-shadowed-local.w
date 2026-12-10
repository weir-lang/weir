// corpus.md §5.L.15 A-callback-shadowed-local ✅ A local that shadows a callback parameter is not that callback

// passing it to an op is no re-entry (trace `log, log`).
//~ TRACE log, log
effect Log { tail op log(n: Int) -> Unit; }
handler L for Log { tail log(n: Int) { event("log") } }
fn run[lg: Log](g: fn() -> Unit) -> Unit {
    { let g = 1; lg.log(g) };
    g()
}
fn main() -> Unit {
    with lg = L {
        run[lg](|| -> Unit { lg.log(2) })
    }
}
//| fn run[lg: Log](g: fn() -> Unit) -> Unit {
//|     { let g = 1; lg.log(g) };
//|     g()
//| }
