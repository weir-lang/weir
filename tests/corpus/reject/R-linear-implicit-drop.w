// corpus.md §5.B R-linear-implicit-drop ❌ R-Linear

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
// --- case ---
//~ ERROR R-Linear @15
//~ UNCHECKED violation linear
fn main() -> Unit { with db = DbLog { { let tx = begin[db](); } } }
//| { let tx = db.begin(); }
