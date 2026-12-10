// corpus.md §5.O.8 A-migrate-guard-abort-value-callee-portable ✅ As R-migrate-guard-abort-value-callee with an `Int` for the abort's value

// `go`'s summary hands its caller the hold of what an abort through `e` carries; `F` aborts with `7`, which may move (value 7).
//~ OUTCOME value 7
effect E { fallible op fail() -> Unit; }
handler F for E { fallible fail() { abort(7) } }
fn go[e: E]() -> Unit { e.fail() on_abort { with io = WorkStealing { io.readable() }; } }
fn main() -> Int {
    with e = F { go[e](); 0 }
}
