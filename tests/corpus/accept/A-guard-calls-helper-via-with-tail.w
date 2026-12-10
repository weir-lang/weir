// corpus.md §5.B A-guard-calls-helper-via-with-tail ✅ `rollback[db]` hands `db` to a handler whose clause performs only `db.log`

// R-guard-calls-helper-via-with with `Wrap`'s `undo` clause performing only `db.log`: the `with`'s facts over Δ_inst are op-level (R-With), so `rollback`'s `aborts` fact is empty and the guard's call is no A edge (decision 341). Outcome: the query aborts, the guard runs `undo`.
//~ OUTCOME value 0
//~ TRACE start, undo
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
effect Undo { fallible op undo() -> Unit; }
handler Wrap[d: Db] for Undo { fallible undo() { d.log("undo"); } }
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
