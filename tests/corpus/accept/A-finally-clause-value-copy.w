// corpus.md §5.O.8 A-finally-clause-value-copy ✅ As R-finally-holds-clause-value with an `Int` clause value

// the held value owes nothing. Unwind "fin". As R-finally-holds-clause-value with an `Int` clause value: nothing held across `finally`'s throw needs a guard.
//~ OUTCOME unwind "fin"
effect E { raise op go() -> Unit; }
handler H[t: Throw] for E { raise go() { 7 } finally { t.throw("fin") } }
fn main[t: Throw]() -> Int { with h = H[t] { h.go() } }
