// corpus.md §5.B R-guard-calls-helper-via-callee ❌ R-OnAbort `rollback[db]` reaches `db.query` through a callee

// As R-guard-calls-helper-queries, with the query one call further: `undo[db]`'s `aborts` fact names `db.query`, so `rollback`'s does too (transitive through the call's own A edge cause). Unchecked, the query aborts out of the guard.
//~ ERROR R-OnAbort @19
//~ UNCHECKED violation cleanup-escape
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn undo[db: Db]() -> Unit { db.query(9); }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx; undo[db]() }
fn main() -> Int {
    with db = Conn {
        db.log("start");
        let tx = Tx {};
        let r = db.query(9) on_abort { rollback[db](tx) };
        commit[db](tx);
        r
    }
}
