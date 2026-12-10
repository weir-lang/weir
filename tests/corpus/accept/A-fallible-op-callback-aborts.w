// corpus.md §5.O.1 A-fallible-op-callback-aborts ✅ a `fallible` op's callback argument aborts to an outer handler: no clause conforming to `fallible` halts
// Decision 3450, the boundary of R-Perform clause 2: only a clause of a `raise` or `terminal` op may be `terminal`; a `fallible` op's clause is `fallible` or `tail` (R-Conform clause 8), so its callback argument may take an A edge (R-raise-op-terminal-clause-callback-aborts is the `raise` neighbour). Trace `caught`.
//~ OUTCOME value ()
//~ TRACE caught
effect Try { fallible op attempt(f: fn() -> Unit) -> Unit; }
handler Run for Try { tail attempt(f: fn() -> Unit) { f() } }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn h[d: Try]() -> Unit { with t = Catch { d.attempt(|| -> Unit { t.throw("x") }); event("after") } }
fn main() -> Unit { with d = Run { h[d]() } }
