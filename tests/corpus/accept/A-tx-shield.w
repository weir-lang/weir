// corpus.md §5.B A-tx-shield ✅ suspends inside `shield` are `linear`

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

//~ OUTCOME value ()
//~ TRACE begin, commit
fn main() -> Unit {
    with db = DbLog {
        with io = LocalExecutor { let tx = begin[db](); shield { io.readable() }; commit[db](tx) }
    }
}
//| let tx = db.begin();  shield { sock.readable() };  tx.commit();
