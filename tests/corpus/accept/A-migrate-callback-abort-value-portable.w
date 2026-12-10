// corpus.md §5.O.8 A-migrate-callback-abort-value-portable ✅ As R-migrate-callback-abort-value with an `Int` for the abort's value

// `run`'s summary hands its caller the hold of what an abort out of the closure supplied for `f` carries; that closure aborts through `e`, and `F` aborts with `7`, which may move (value 7).
//~ OUTCOME value 7
effect E { fallible op fail() -> Unit; }
handler F for E { fallible fail() { abort(7) } }
fn run(f: fn() -> Unit) -> Unit { f() on_abort { with io = WorkStealing { io.readable() }; } }
fn main() -> Int {
    with e = F { run(|| -> Unit { e.fail() }); 0 }
}
