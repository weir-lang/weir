// corpus.md §5.K.3 R-tracked-release-linear ❌ R-Linear

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
// --- case ---
// the same (as R-drop-body-linear) holds for drop glue run by a tracked release (monitor: linear). Releasing `t` runs the drop glue of Leak, which implicitly drops a linear value.
//~ ERROR R-Linear @15
//~ UNCHECKED violation linear
struct Leak: destruct {} drop { let t = Tx {}; () }
fn main[al: Alloc]() -> Unit { let t = tracked_arena[al](); let g = alloc_ref(t, Leak {}); destroy t }
//| let t = tracked_arena(); let g = alloc_ref(t, Leak {}); destroy t
