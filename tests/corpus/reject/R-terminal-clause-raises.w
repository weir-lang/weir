// corpus.md §5.J R-terminal-clause-raises ❌ R-Conform (an A edge escapes a `terminal` clause) Core W reports R-Bound (decision 125)
// the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
// --- shared setup (corpus.md §5.J) ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
struct Guard: destruct {} drop { event("drop:guard") }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---
//~ ERROR R-Bound @19
//~ UNCHECKED violation terminal-return
handler Quiet[t: Throw] for Panic { terminal panic(m: Str) { t.throw("oops") } }
fn main[t: Throw]() -> Int { with q = Quiet[t] { index[q](7) } }
//| handler Quiet for Panic { terminal fn panic(&self, i: &PanicInfo) -> ! { throw(Oops) } }
