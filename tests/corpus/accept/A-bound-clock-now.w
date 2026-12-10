// corpus.md §5.J A-bound-clock-now ✅ a function within `realtime` reads a `Clock` whose `sleep` suspends
// `realtime` limits edges, not the effect: `now` is `tail` and takes no edge, so the `Clock` capability is admitted although another of its ops suspends (effect-bounds.md §4.5). Before, clause 5 excluded the whole effect for its S op.
//~ OUTCOME value 5
effect Clock { tail op now() -> Int; once op sleep(d: Int) -> Unit; }
handler Fake for Clock { tail now() { 5 } once sleep(d: Int) cont k { resume k(()) } }
fn stamp[c: Clock]() -> Int within realtime { c.now() }
fn main() -> Int { with c = Fake { stamp[c]() } }
