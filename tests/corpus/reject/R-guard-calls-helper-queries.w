// corpus.md §5.B R-guard-calls-helper-queries ❌ R-OnAbort `rollback[db]` in an `on_abort` block performs `db.query`, supplied as `fallible`

// A-guard-calls-tail-only-helper with `rollback` performing `db.query` too: its `aborts` fact names `db.query`, which is supplied as `fallible`, so the call is an A edge inside cleanup. Unchecked, the query aborts out of the guard.
//~ ERROR R-OnAbort @18
//~ UNCHECKED violation cleanup-escape
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx; db.query(9); }
fn main() -> Int {
    with db = Conn {
        db.log("start");
        let tx = Tx {};
        let r = db.query(9) on_abort { rollback[db](tx) };
        commit[db](tx);
        r
    }
}
