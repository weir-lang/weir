// corpus.md §5.C A-env-decl ✅ the same (as R-env-decl) with `f: impl Fn(&Tx) -> T noabort`

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
pub fn with_tx[db: Db any](f: fn(Int) -> Int within edges {S}) -> Int {
    let tx = begin[db]();
    let r = f(1);
    commit[db](tx);
    r
}
// --- case ---
//~ OUTCOME value 2
//~ TRACE begin, commit
fn main() -> Int { with db = DbLog { with_tx[db](|x: Int| -> Int { x +% 1 }) } }
