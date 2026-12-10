// corpus.md §5.K.3 R-retire-block-edge ❌ R-OnAbort

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
struct N: forget { x: Int }
effect K { tail op k() -> Unit; }
handler Keep[f: Free](b: Box[_] N) for K { tail k() { () } finally { let b = self.b; destroy[f] b } }
// --- case ---
// an abort to an outer handler escapes the `with` of a handler whose state holds a box, which its `finally` frees, and with it the `on_abort` block (monitor: cleanup-escape).
//~ ERROR R-OnAbort @23
//~ UNCHECKED violation cleanup-escape
fn main[t: Throw, al: Alloc]() -> Unit {
    with db = DbLog {
        let tx = begin[db]();
        t.throw("boom") on_abort {
            rollback[db](tx);
            with k = Keep[al](new[al] N { x: 1 }) { t.throw("x") }
        };
        commit[db](tx)
    }
}
//| handler Keep(b: Box<N>) for K with f: Free { fn k() {} finally { let b = self.b; destroy b } }
//| throw("boom") on_abort { rollback(tx); with k = Keep(new N { x: 1 }) { throw("x") } };
