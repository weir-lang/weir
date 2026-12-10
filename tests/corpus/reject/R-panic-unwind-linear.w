// corpus.md §5.J R-panic-unwind-linear ❌ R-Edge(A)
// Under `catch_panic`, `panic` takes an A edge.
// --- shared setup (corpus.md §5.J) ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
struct Guard: destruct {} drop { event("drop:guard") }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---
//~ ERROR R-Edge @22
//~ UNCHECKED violation linear
fn main() -> Unit {
    with db = DbLog {
        with cp = CatchPanic {
            let tx = begin[db]();
            let x = index[cp](7);
            commit[db](tx)
        }
    }
}
//| with catch_panic() { let tx = db.begin(); let x = v[i]; tx.commit(); }
