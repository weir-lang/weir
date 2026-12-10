// corpus.md §5.O.8 A-migrate-clause-callback-abort-value-portable ✅ As R-migrate-clause-callback-abort-value with an `Int` for the abort's value

// The perform site judges the closure it supplies for `run`'s callback argument: it aborts through `e`, and `F` aborts with `7`, which may move (value 7).
//~ OUTCOME value 7
effect E { fallible op fail() -> Unit; }
handler F for E { fallible fail() { abort(7) } }
effect Mv { tail op run(f: fn() -> Unit) -> Unit; }
handler RM for Mv { tail run(f: fn() -> Unit) { f() on_abort { with io = WorkStealing { io.readable() }; } } }
fn main() -> Int {
    with e = F { with m = RM { m.run(|| -> Unit { e.fail() }) }; 0 }
}
