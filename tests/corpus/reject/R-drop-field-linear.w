// corpus.md §5.K.3 R-drop-field-linear ❌ R-Linear

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
// --- case ---
// the same (as R-drop-body-linear) holds for the drop glue of a field (monitor: linear). The drop glue of a field is checked like any body: Leak implicitly drops a linear value.
//~ ERROR R-Linear @15
//~ UNCHECKED violation linear
struct Leak: destruct {} drop { let t = Tx {}; () }
struct Outer: destruct { l: Leak }
fn main() -> Unit { let g = Outer { l: Leak {} }; destroy g }
//| struct Outer: destruct { l: Leak }
//| let g = Outer { l: Leak {} }; destroy g
