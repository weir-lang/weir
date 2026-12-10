// corpus.md §5.B R-tx-cancel ❌ R-Edge(A), where the A edge comes from a `once` suspend

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
handler Cancelling for Io { once readable() cont k { cancel k } }
// --- case ---
// The A edge comes from a `once` suspend; this executor cancels it.
//~ ERROR R-Edge @18
//~ UNCHECKED violation linear
fn main() -> Unit {
    with db = DbLog { with io = Cancelling { let tx = begin[db](); io.readable(); commit[db](tx) } }
}
//| let tx = db.begin();  sock.readable();  tx.commit();
