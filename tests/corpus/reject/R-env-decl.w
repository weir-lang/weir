// corpus.md §5.C R-env-decl ❌ R-Envelope-Decl (inferred ε_f = `{S}`)

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
pub fn with_tx[db: Db any](f: fn(Int) -> Int) -> Int {
    let tx = begin[db]();
    let r = f(1);
    commit[db](tx);
    r
}
// --- case ---

//~ ERROR R-Envelope-Decl @12
fn main() -> Int { with db = DbLog { with_tx[db](|x: Int| -> Int { x +% 1 }) } }
//| pub fn with_tx<T>(db: &Db, f: impl Fn(&Tx) -> T) -> T {
//|     let tx = db.begin(); let r = f(&tx); tx.commit(); r
//| }
