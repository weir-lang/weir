// corpus.md §5.W A-panic-detail-halts ✅ R-PanicSite: `panic_detail[p](m, detail)` performs `p.panic(m)`, and under the root's `Panic` the halt reads `m: <detail>`, the detail's bytes as trace text (decision 4885)
// A catching handler's clause receives `m` alone, as `panic_bounds`'s receives its plain message; the root's halt appends the detail, each byte outside UTF-8 as U+FFFD, as `weir_rt_fatal_detail` does natively. A detail holding `, ` would read as two trace events, so this one has none.
//~ OUTCOME halt "check failed: left � right 2"
//~ TRACE check failed, fatal:check failed: left � right 2
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0 }
}
fn check[p: Panic](ok: Bool) -> Int {
    if ok { 1 } else { panic_detail[p]("check failed", b"left \xff right 2") }
}
fn main[pn: Panic]() -> Int {
    let caught = with p = CatchPanic { check[p](false) };
    caught +% check[pn](true) +% check[pn](false)
}
