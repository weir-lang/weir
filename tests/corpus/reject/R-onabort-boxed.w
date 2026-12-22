// corpus.md §5.K.3 R-onabort-boxed ❌ R-Canonical: `t.throw("x") on_abort b` with `b: Box[_] Tx`: the shorthand names a value whose own type designates its consumer. `Tx`'s would take what the box holds and leave its block unfreed; A-onabort-boxed-unboxed moves it out first
//~ ERROR R-Canonical @14
//~ UNCHECKED violation explicit-drop

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
// --- case ---
fn main[alloc: Alloc, t: Throw]() -> Unit {
    with db = DbLog {
        let b = new[alloc] Tx {}; t.throw("x") on_abort b; ()
    }
}
