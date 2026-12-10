// corpus.md §5.J A-canonical-shorthand ✅ R-Canonical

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
// `weir elaborate` shows `on_abort { tx.rollback() }`. `on_abort tx` resolves Tx's canonical consumer `rollback` and its `Db` capability lexically.
//~ OUTCOME unwind "bad input"
//~ TRACE begin, commit, begin, rollback
fn f[db: Db, t: Throw](x: Int) -> Unit {
    let tx = begin[db]();
    let n = parse[t](x) on_abort tx;
    commit[db](tx)
}
fn main[t: Throw]() -> Unit { with db = DbLog { f[db, t](5); f[db, t](0 -% 1) } }
//| fn f(db: &Db, x: &str) with Db, Throw<ParseError> { let tx = db.begin(); parse(x) on_abort tx?; tx.commit(); }
