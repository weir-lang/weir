// corpus.md §5.O.8 A-migrate-guard-own-abort-value-portable ✅ As R-migrate-guard-own-abort-value with an `Int` for the abort's value

// Decision 12814: the clause guards its own `abort(7)`, whose value it sees at its answer type, `Int`, which may move (value 7).
//~ OUTCOME value 7
effect E { fallible op fail() -> Unit; }
handler F for E { fallible fail() { abort(7) on_abort { with io = WorkStealing { io.readable() }; } } }
fn main() -> Int {
    with e = F { e.fail(); 0 }
}
