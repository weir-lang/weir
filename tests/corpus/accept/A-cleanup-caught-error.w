// corpus.md §5.J A-cleanup-caught-error ✅ R-OnAbort, R-Edge (`L_h`)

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
// An error that is thrown and caught entirely inside cleanup is legal. Its A edge targets a handler inside
// the cleanup block, so `tx` is not in `L_h` and needs no guard. The pending outer reason is unchanged.
//~ OUTCOME unwind "bad input"
//~ TRACE begin, log-failed, rollback
handler LogFailed for Throw { raise throw(m: Str) { event("log-failed") } }
fn write_cleanup_log[t: Throw]() -> Unit { t.throw("disk full") }
fn main[t: Throw]() -> Unit {
    with db = DbLog {
        let tx = begin[db]();
        let n = parse[t](0 -% 1) on_abort {
            with c = LogFailed { write_cleanup_log[c]() };
            rollback[db](tx)
        };
        commit[db](tx)
    }
}
//| let tx = db.begin();
//| parse(x) on_abort {                                   // parse throws "bad input"
//|     catch { write_cleanup_log()? };                   // throws "disk full"; the catch clause records `log-failed`
//|     tx.rollback()
//| }?;
//| tx.commit();
//| //~ OUTCOME unwind "bad input"
//| //~ TRACE begin, log-failed, rollback
