// corpus.md §5.H.1 R-tracked-linear ❌ R-RegionRef(tracked: destr)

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
//~ ERROR R-RegionRef @14
fn main[al: Alloc]() -> Unit { with db = DbLog { let t = tracked_arena[al](); let x = alloc_ref(t, begin[db]()); destroy t } }
//| let t = tracked_arena();  t.alloc_ref(db.begin());
