// corpus.md §5.B A-guard-calls-tail-only-helper ✅ an `on_abort` block calls `rollback[db]`, which performs only `db.log`, with `db` supplied as `query: fallible`

// The agent-edit shape (research/agent-edit.md, A5): `rollback` performs only the `tail` `log`, so its summary's `aborts` fact for `db` is empty and the call takes no A edge, although `db` is supplied with `query: fallible` (R-Edge: a call's A edge through a capability comes from the ops the callee may abort through; decision 341). Outcome: `query(9)` aborts, the guard rolls back.
//~ OUTCOME value 0
//~ TRACE start, rollback
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn main() -> Int {
    with db = Conn {
        db.log("start");
        let tx = Tx {};
        let r = db.query(9) on_abort { rollback[db](tx) };
        commit[db](tx);
        r
    }
}
