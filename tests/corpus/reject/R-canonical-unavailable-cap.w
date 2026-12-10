// corpus.md §5.J R-canonical-unavailable-cap ❌ R-Canonical (`rollback` needs `db`, and `f`'s Δ lacks it; `commit` is `with {}` here)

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
fn commit_free(tx: Tx) -> Unit { discard tx }
fn f[t: Throw](tx: Tx, x: Int) -> Unit { let n = parse[t](x) on_abort tx; commit_free(tx) }
fn main[t: Throw]() -> Unit { with db = DbLog { let tx = begin[db](); f[t](tx, 1) } }
//| fn f(tx: Tx, x: &str) with Throw<ParseError> { parse(x) on_abort tx?; tx.commit(); }
