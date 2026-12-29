// corpus.md §5.J A-pause-tail-clause-on-a-cycle-reads ✅ a `tail` clause calls the function that installs its handler with a capability that has a suspending op, which neither performs
// The twin of R-pause-tail-clause-on-a-cycle: the least fixpoint of `pauses` over the cycle is empty.
//~ OUTCOME value 1
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
effect Q { tail op q() -> Int; }
handler H for Y { tail read() { 1 } linear rest() cont k { resume k(()) } }
handler K[y: Y] for Q shared { tail q() { f[y](0) } }
fn f[y: Y](n: Int) -> Int { if n < 1 { y.read() } else { with q = K[y] { q.q() } } }
fn main() -> Int { with y = H { f[y](3) } }
