// corpus.md §5.B R-onabort-cancellable ❌ R-OnAbort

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
// The `once` suspend in cleanup is cancellable (an A edge).
//~ ERROR R-OnAbort @20
//~ UNCHECKED violation cleanup-escape
fn main[t: Throw]() -> Unit {
    with db = DbLog {
        with io = LocalExecutor {
            let tx = begin[db]();
            let n = parse[t](0 -% 1) on_abort { rollback[db](tx); io.readable() };
            commit[db](tx)
        }
    }
}
//| fetch() on_abort { sock.readable(); tx.rollback() }?;
