// corpus.md §5.B A-onabort-linear-suspend ✅ R-OnAbort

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
// A `linear` suspend in cleanup has no A edge; the pending abort survives the resumption.
//~ OUTCOME unwind "bad input"
//~ TRACE begin, flushed, rollback
effect Flush { linear op flush() -> Unit; }
handler Flusher for Flush { linear flush() cont k { event("flushed"); resume k(()) } }
fn main[t: Throw]() -> Unit {
    with db = DbLog {
        with fl = Flusher {
            let tx = begin[db]();
            let n = parse[t](0 -% 1) on_abort { fl.flush(); rollback[db](tx) };
            commit[db](tx)
        }
    }
}
//| fetch() on_abort { tx.rollback_async() }?;                // linear-kind suspend
