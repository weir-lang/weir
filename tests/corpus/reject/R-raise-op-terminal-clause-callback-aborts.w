// corpus.md §5.O.1 R-raise-op-terminal-clause-callback-aborts ❌ R-Conform (a `raise` op's callback argument aborts, and a `terminal` clause may implement the op)

// `die` is declared `raise`, which a `terminal` clause implements (R-Conform clause 1), so `h`, seeing only `d: Die`, admits no edge for its callback argument: the termination restriction is R-Conform at the perform (R-Perform clause 2; R-Envelope before decision 3450). Before decision 264 `h` admitted every edge and the program was accepted; unchecked, `Fail`'s `terminal` clause propagates the throw.
//~ ERROR R-Conform @9
//~ UNCHECKED violation terminal-return
effect Die { raise op die(f: fn() -> Unit) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn h[d: Die]() -> Unit { with t = Catch { d.die(|| -> Unit { t.throw("x") }) } }
fn main[pr: Process]() -> Unit { with d = Fail[pr] { h[d]() } }
