// corpus.md §5.J R-canonical-shape ❌ R-Canonical (returns a value and has an A edge)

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
//~ ERROR R-Canonical @19
#[on_abort = rollback2]
struct Tx2: linear {}
fn rollback2[t: Throw](tx: Tx2) -> Int { discard tx; t.throw("db error") }
fn main() -> Unit { () }
//| #[on_abort = rollback] struct Tx2: ~Destruct { … }
//| impl Tx2 { fn rollback(self) -> Result<(), DbError> with Throw<DbError> { … } }
