// corpus.md §5.B A-canonical-consumer-tail-only ✅ `#[on_abort = rollback]` with `rollback[db]` performing only `db.log`, `db` supplied as `query: fallible`

// A-guard-calls-tail-only-helper as a canonical guard: the canonical consumer receives `db`, which is supplied with `query: fallible`, but `rollback` may abort through no op of it, so the guard is no A edge (R-OnAbort, decision 341). R-canonical-consumer-aborts is the consumer that throws.
//~ OUTCOME value 0
//~ TRACE start, rollback
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
#[on_abort = rollback]
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn main() -> Int {
    with db = Conn {
        db.log("start");
        let tx = Tx {};
        let r = db.query(9) on_abort tx;
        commit[db](tx);
        r
    }
}
