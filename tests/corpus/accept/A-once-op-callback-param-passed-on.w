// corpus.md §5.O.1 A-once-op-callback-param-passed-on ✅ a callback parameter passed on to a `once` op, whose clause is never `terminal`
// Decision 3450, the boundary of R-Perform clause 2: R-terminal-callback-param-passed-on is R-Conform because a `terminal` clause may run `g` under its halting frame; no clause conforming to `once` (`once`, `linear`, `tail`) halts, so passing `g` on is accepted. Trace `ran`.
//~ OUTCOME value ()
//~ TRACE ran
effect Go { once op go(f: fn() -> Unit) -> Unit; }
handler Now for Go { tail go(f: fn() -> Unit) { f() } }
fn h[d: Go](g: fn() -> Unit) -> Unit { d.go(g) }
fn main() -> Unit { with d = Now { h[d](|| -> Unit { event("ran") }) } }
