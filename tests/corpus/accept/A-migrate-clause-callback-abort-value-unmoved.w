// corpus.md §5.O.8 A-migrate-clause-callback-abort-value-unmoved ✅ As R-migrate-clause-callback-abort-value with a guard that suspends on `LocalExecutor`, which does not move the task

// Decision 12814: `RM`'s clause does not move the task on its callback argument's abort path, so the perform site does not judge the closure's `Rc` (value 7).
//~ OUTCOME value 7
effect E { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for E { fallible fail() { abort(rc[al](7)) } }
effect Mv { tail op run(f: fn() -> Unit) -> Unit; }
handler RM for Mv { tail run(f: fn() -> Unit) { f() on_abort { with io = LocalExecutor { io.readable() }; } } }
fn main[al: Alloc, fr: Free]() -> Int {
    let r = with e = F[al] { with m = RM { m.run(|| -> Unit { e.fail() }) }; rc[al](0) };
    let v = *r;
    destroy[fr] r;
    v
}
