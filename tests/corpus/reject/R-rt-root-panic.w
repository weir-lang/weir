// corpus.md §5.J R-rt-root-panic ❌ R-BoundSupply
// `panic` is supplied by the root `panic_is_fatal`, whose clause row reaches `{alloc, stderr}`.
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
//~ ERROR R-BoundSupply @18
fn cb[p: Panic](x: Int) -> Int within realtime { if x > 7 { p.panic("oob") } else { x } }
fn main[p: Panic]() -> Int { cb[p](3) }
//| fn cb(out: &mut [f32]) within realtime { out[7] = 0.0; }
//| fn entry(out: &mut [f32]) with root { cb(out) }
