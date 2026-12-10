// corpus.md §5.U A-return-crosses-finally-throws ✅ R-With
//~ OUTCOME unwind "fin"
//~ TRACE body

// `return 42` across `with h = H[t]` is a structured exit, not an abort, so `finally` does not run as cleanup and may itself abort to `t` (`outcome: unwind "fin"`).
effect E { tail op ping() -> Unit; }
handler H[t: Throw] for E { tail ping() { event("body") } finally { t.throw("fin") } }
fn f[t: Throw]() -> Int {
    with h = H[t] {
        h.ping();
        return 42
    }
}
fn main[t: Throw]() -> Int { f[t]() }
