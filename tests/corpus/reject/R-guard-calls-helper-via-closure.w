// corpus.md §5.B R-guard-calls-helper-via-closure ❌ R-OnAbort `rollback[db]` reaches `db.query` through a closure it calls

// As R-guard-calls-helper-queries, with the query inside a closure `rollback` calls: the closure's A edge is `rollback`'s own, caused by `db.query`, so the fact names it. Unchecked, the query aborts out of the guard.
//~ ERROR R-OnAbort @18
//~ UNCHECKED violation cleanup-escape
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { let f = || -> Int { db.query(9) }; discard tx; f(); }
fn main() -> Int {
    with db = Conn {
        db.log("start");
        let tx = Tx {};
        let r = db.query(9) on_abort { rollback[db](tx) };
        commit[db](tx);
        r
    }
}
