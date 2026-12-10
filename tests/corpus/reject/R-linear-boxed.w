// corpus.md §5.K.3 R-linear-boxed ❌ R-Linear

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
// --- case ---
// `Box[r] Tx` owns a linear value, so it is linear and has no destructor.
//~ ERROR R-Linear @14
fn main[alloc: Alloc]() -> Unit { with db = DbLog { let b = new[alloc] Tx {}; destroy b } }
//| let b = new[alloc] Tx {}; destroy b
