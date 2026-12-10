// corpus.md §5.K.14 A-clause-abort-ends-at-with ✅ A `fallible` clause's `abort` ends at its own `with` and does not cross `Fin`'s, so `Fin`'s aborting `finally` is not cleanup (`unwind "late"`)

// (kills `src/check/handlers.rs:368:34: replace < with <= in Checker<'p>::check_with`) A `fallible` clause's `abort` ends at its own `with`: it does not cross the enclosing `with` of `Fin`, so `Fin`'s aborting `finally` never runs as cleanup (R-OnAbort).
//~ OUTCOME unwind "late"
effect Try { fallible op get() -> Int; }
handler Give for Try { fallible get() { abort(0) } }
effect Nap { tail op nap() -> Unit; }
handler Fin[t: Throw] for Nap { tail nap() { () } finally { t.throw("late") } }
fn main[t: Throw]() -> Int {
    with n = Fin[t] { with g = Give { g.get() } }
}
//| effect Try { fallible op get() -> Int; }
//| handler Give for Try { fallible get() { abort(0) } }
//| effect Nap { tail op nap() -> Unit; }
//| handler Fin[t: Throw] for Nap { tail nap() { () } finally { t.throw("late") } }
//| fn main[t: Throw]() -> Int {
//|     with n = Fin[t] { with g = Give { g.get() } }
//| }
