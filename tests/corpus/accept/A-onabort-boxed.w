// corpus.md §5.K.3 A-onabort-boxed ✅ R-Canonical

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
// --- case ---
// `Box[r] Tx` designates Tx's canonical consumer, so the shorthand guard consumes it on abort.
//~ OUTCOME unwind "x"
//~ TRACE rollback
fn main[alloc: Alloc, t: Throw]() -> Unit {
    with db = DbLog { let b = new[alloc] Tx {}; t.throw("x") on_abort b; () }
}
//| let b = new[alloc] Tx {}; t.throw("x") on_abort b;   // unwind "x", trace: rollback
