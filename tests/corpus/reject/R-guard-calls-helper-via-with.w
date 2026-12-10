// corpus.md §5.B R-guard-calls-helper-via-with ❌ R-OnAbort `rollback[db]` passes `db` to a handler whose clause performs `db.query`

// As R-guard-calls-helper-queries, with `db` handed to a `with` of `Wrap[db]`, whose `fallible` `undo` clause performs `db.query`: the `with`'s A edge through Δ_inst (R-With's facts) is caused by `db.query`, so `rollback`'s fact names it. Unchecked, the query aborts out of the guard.
//~ ERROR R-OnAbort @20
//~ UNCHECKED violation cleanup-escape
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
effect Undo { fallible op undo() -> Unit; }
handler Wrap[d: Db] for Undo { fallible undo() { d.log("undo"); d.query(9); } }
fn rollback[db: Db](tx: Tx) -> Unit { discard tx; with w = Wrap[db] { w.undo() } }
fn main() -> Int {
    with db = Conn {
        db.log("start");
        let tx = Tx {};
        let r = db.query(9) on_abort { rollback[db](tx) };
        commit[db](tx);
        r
    }
}
