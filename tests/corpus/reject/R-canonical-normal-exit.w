// corpus.md §5.J R-canonical-normal-exit ❌ R-Linear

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
// The annotation gives no default for the normal path. The annotation supplies no normal-exit consumer.
//~ ERROR R-Linear @19
//~ UNCHECKED violation linear
fn main[t: Throw]() -> Unit { with db = DbLog { let tx = begin[db](); let n = parse[t](1) on_abort tx; } }
//| { let tx = db.begin(); parse(x) on_abort tx?; }
