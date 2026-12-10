// corpus.md §5.J R-cleanup-escape ❌ R-OnAbort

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
// The same program (as A-cleanup-caught-error) without `catch`, with the consumer first (`tx.rollback(); write_cleanup_log()?`). The inner throw escapes the cleanup boundary.
//~ ERROR R-OnAbort @23
//~ UNCHECKED violation cleanup-escape
fn write_cleanup_log[t: Throw]() -> Unit { t.throw("disk full") }
fn main[t: Throw]() -> Unit {
    with db = DbLog {
        let tx = begin[db]();
        let n = parse[t](0 -% 1) on_abort { rollback[db](tx); write_cleanup_log[t]() };
        commit[db](tx)
    }
}
