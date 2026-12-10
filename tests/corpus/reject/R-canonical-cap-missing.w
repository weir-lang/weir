// corpus.md §5.M.2 R-canonical-cap-missing ❌ R-Canonical

// The canonical consumer needs a `Db`, and none is in scope at the guard (ambient monitor).
//~ ERROR R-Canonical @12
//~ UNCHECKED violation ambient
effect Db { tail op log(m: Str) -> Unit; }
#[on_abort = rollback]
struct Tx: linear {}
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn main[t: Throw]() -> Unit {
    let tx = Tx {};
    let n = t.throw("x") on_abort tx;
    discard tx
}
