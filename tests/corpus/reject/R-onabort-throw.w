// corpus.md §5.B R-onabort-throw ❌ R-OnAbort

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
//~ ERROR R-OnAbort @19
//~ UNCHECKED violation cleanup-escape
fn rollback_or_throw[db: Db, t: Throw](tx: Tx) -> Unit { rollback[db](tx); t.throw("rollback failed") }
fn main[t: Throw]() -> Unit {
    with db = DbLog {
        let tx = begin[db]();
        let n = parse[t](0 -% 1) on_abort { rollback_or_throw[db, t](tx) };
        commit[db](tx)
    }
}
//| parse(x) on_abort { tx.rollback_or_throw()? }?;
