// corpus.md §5.H.1 A-retire-adapter ✅ the consumer is named explicitly by a destructible adapter, held as handler state and destroyed by the handler's `finally` with the `Db` that `droprow(RollbackOnDrop)` names

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db shared { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
struct RollbackOnDrop: destruct { tx: Tx } drop[db: Db] { rollback[db](self.tx) }
// --- case ---
// A linear `Tx` held as `Hold`'s state has no destructor its `finally` could run (R-Linear); the adapter
// names the consumer, and `Hold` captures the `db` its glue performs on, so the `with`'s end rolls back.
//~ OUTCOME value ()
//~ TRACE begin, rollback
effect Mark { tail op mark() -> Unit; }
handler Hold[db: Db](a: RollbackOnDrop) for Mark { tail mark() { db.log("held") } finally { let x = self.a; destroy[db] x } }
fn main() -> Unit {
    with db = DbLog {
        with h = Hold[db](RollbackOnDrop { tx: begin[db]() }) { () }
    }
}
//| handler Hold(a: RollbackOnDrop) for Mark with db: Db { fn mark() { () } finally { let x = self.a; destroy x } }
//| with h = Hold[db](RollbackOnDrop { tx: begin() }) { () }
