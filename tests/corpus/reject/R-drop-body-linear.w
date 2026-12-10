// corpus.md §5.K.3 R-drop-body-linear ❌ R-Linear

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
// --- case ---
// drop glue is checked like any body, so it may not implicitly drop a linear value (monitor: linear).
//~ ERROR R-Linear @15
//~ UNCHECKED violation linear
struct Leak: destruct {} drop { let t = Tx {}; () }
fn main() -> Unit { let g = Leak {}; destroy g }
//| struct Leak: destruct {} drop { let t = Tx {}; () }
