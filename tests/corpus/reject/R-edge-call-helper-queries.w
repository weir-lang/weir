// corpus.md §5.B R-edge-call-helper-queries ❌ R-Edge a linear `Tx` unguarded across `audit[db]`, which performs `db.query`

// A-edge-call-tail-only-helper with `audit` performing `db.query`: its `aborts` fact names `db.query`, supplied as `fallible`, so the call is an A edge with `tx` live and unguarded. Unchecked, the query aborts and `tx` is never consumed.
//~ ERROR R-Edge @17
//~ UNCHECKED violation linear
effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db {
    tail log(m: Str) { event(m) }
    fallible query(n: Int) { if n > 5 { abort(0) } else { n } }
}
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn audit[db: Db](n: Int) -> Int { db.log("audit"); db.query(n) }
fn main() -> Int {
    with db = Conn {
        let tx = Tx {};
        let r = audit[db](9);
        commit[db](tx);
        r
    }
}
