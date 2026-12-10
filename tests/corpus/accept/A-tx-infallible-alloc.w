// corpus.md §5.B A-tx-infallible-alloc ✅ the same body (as R-tx-fallible-alloc) under root `heap`, whose declared kind for `alloc` is `fn`

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
struct V: forget { x: Int }
// --- case ---
// The root heap declares `alloc` at kind `tail`.
//~ OUTCOME value ()
//~ TRACE begin, commit
fn main[alloc: Alloc, fr: Free]() -> Unit {
    with db = DbLog {
        let tx = begin[db]();
        let v = new[alloc] V { x: 1 };
        destroy v;
        commit[db](tx)
    }
}
