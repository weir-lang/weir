// corpus.md §5.J R-terminal-clause-diverges ❌ R-Conform (does not end in an outer terminal op)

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
// Termination restriction: `loop {}` has type `!` but performs `diverge`.
//~ ERROR R-Conform @19
//~ UNCHECKED inconclusive fuel
handler Spin for Panic { terminal panic(m: Str) { loop {} } }
fn main() -> Int { with s = Spin { index[s](7) } }
//| handler Spin for Panic { terminal fn panic(&self, i: &PanicInfo) -> ! { loop {} } }
