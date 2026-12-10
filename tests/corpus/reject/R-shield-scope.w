// corpus.md §5.K.1 R-shield-scope ❌ R-Edge `shield` ends with its block, so a later `once` suspend takes its A edge again

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
handler Cancelling for Io { once readable() cont k { cancel k } }
// --- case ---

//~ ERROR R-Edge @17
//~ UNCHECKED violation linear
fn main() -> Unit {
    with db = DbLog { with io = Cancelling { let tx = begin[db](); shield { () }; io.readable(); commit[db](tx) } }
}
//| let tx = begin[db](); shield { () }; io.readable(); commit[db](tx)   // io = Cancelling
