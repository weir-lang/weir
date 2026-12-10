// corpus.md §5.B A-edge-call-tail-only-helper ✅ a linear `Tx` unguarded across `audit[db]`, which performs only `db.log`, `db` supplied as `query: fallible`

// R-Edge at a call takes an A edge through `db` only for the ops `audit`'s summary may abort through (`aborts`, decision 341): none, so the unguarded `tx` is not live across an A edge. R-edge-call-helper-queries is the helper that queries.
//~ OUTCOME value 3
//~ TRACE audit, commit
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn audit[db: Db](n: Int) -> Int { db.log("audit"); n }
fn main() -> Int {
    with db = Conn {
        let tx = Tx {};
        let r = audit[db](3);
        commit[db](tx);
        r
    }
}
