// corpus.md §5.V A-lock-abort-releases ✅ R-Envelope
// Under `CatchPanic`, `f` panics inside `l.with_lock(&m, f)`; unwinding releases the lock as cleanup (systems.md §5.3, §5.7), so the next `with_lock` on `m` succeeds and observes the updated state.
//~ OUTCOME value 15
//~ TRACE first, panic, second
handler CatchPanic for Panic {
    raise panic(m: Str) { event("panic"); () }
}
fn main[l: Lock]() -> Int {
    let m = mutex(5);
    with p = CatchPanic {
        l.with_lock(&m, |x: &mut Int| -> Unit {
            *x = *x +% 3;
            event("first");
            p.panic("boom")
        })
    };
    l.with_lock(&m, |x: &mut Int| -> Int {
        event("second");
        *x = *x +% 7;
        *x
    })
}
