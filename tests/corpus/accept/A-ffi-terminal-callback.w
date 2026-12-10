// corpus.md §5.J A-ffi-terminal-callback ✅ R-FFI-Unwind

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
// The same program (as R-ffi-unwind-callback) under the root handler: `panic` is terminal, so the callback has no edges. Under the root, `panic` is terminal, so the callback has no edges and plain "C" is fine.
//~ OUTCOME value 4
//~ TRACE
extern "C" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn main[p: Panic]() -> Int {
    let cmp = |a: Int, b: Int| -> Int { if a > 100 { p.panic("cmp") } else { a -% b } };
    sort_by(5, cmp)
}
