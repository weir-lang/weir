// corpus.md §5.J R-cleanup-captured-unwind ❌ R-OnAbort (the captured `cp` takes an A edge, and it is not rebound)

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
// *Rule interaction (found by M0).* If the escaping call comes *before* the consumer, as in `{ check(); tx.rollback() }`, R-Edge also fires. `tx` is live and unguarded across an A edge inside the cleanup, and that edge leaves the block. Both diagnostics are correct. These two cases put the consumer first so that each isolates R-OnAbort. The closure captured `cp` (kind raise); cleanup does not rebind it.
//~ ERROR R-OnAbort @23
//~ UNCHECKED violation cleanup-escape
fn main[t: Throw]() -> Unit {
    with db = DbLog {
        with cp = CatchPanic {
            let tx = begin[db]();
            let check = || -> Unit { cp.panic("x") };
            let n = parse[t](0 -% 1) on_abort { rollback[db](tx); check() };
            commit[db](tx)
        }
    }
}
//| with cp = catch_panic() {
//|     let tx = db.begin();
//|     let check = || cp.panic(&info);
//|     parse(x) on_abort { tx.rollback(); check() }?;
//|     tx.commit();
//| }
