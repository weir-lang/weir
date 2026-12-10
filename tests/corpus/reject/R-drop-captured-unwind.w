// corpus.md §5.J R-drop-captured-unwind ❌ R-DropRow (`A ∈ ω_drop` through the stored callback) Core W reports R-Bound (decision 125)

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
// the glue is checked once, inference narrows the bound that would remove the error, and R-Bound is at the `destroy` (or `retire`) that supplies the capability. Core W transcription: the stored callback's captured capability is passed to the drop glue.
//~ ERROR R-Bound @20
//~ UNCHECKED violation cleanup-escape
struct OnDrop: destruct {} drop[cp: Panic] { cp.panic("x") }
fn main() -> Unit { with cp = CatchPanic { let g = OnDrop {}; destroy[cp] g } }
//| struct OnDrop<F: Fn()> { f: F }
//| impl Drop for OnDrop<F> { fn drop(&own self) { (self.f)() } }
//| with cp = catch_panic() { let g = OnDrop { f: || cp.panic(&info) }; work(); }   // implicit drop of g
