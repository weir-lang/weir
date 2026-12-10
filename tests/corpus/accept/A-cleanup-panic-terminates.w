// corpus.md §5.J A-cleanup-panic-terminates ✅ R-CleanupPanic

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
// A panic during abort cleanup halts the process, and `catch_panic` never sees a second unwind. Cleanup events that ran *before* the panic do appear. Nothing after the panic appears: not the rest of the consumer,
// not the outer guard, and not the handler. The guard body is elaborated under PanicIsFatal (R-CleanupPanic). Cleanup events before the panic appear; the rest of the consumer, the outer guard and `caught` do not.
//~ OUTCOME halt "oob"
//~ TRACE begin, cleanup, fatal:oob
fn log_entry[p: Panic](k: Int) -> Unit { let v = index[p](k); () }
fn main[t: Throw, f: Fatal]() -> Unit {
    with db = DbLog {
        with cp = CatchPanic {
            let g = Guard {};
            let tx = begin[db]();
            let n = (parse[t](0 -% 1) on_abort {
                event("cleanup");
                with fp = PanicIsFatal[f] { log_entry[fp](9) };
                event("after");
                rollback[db](tx)
            }) on_abort { destroy g };
            commit[db](tx);
            destroy g
        }
    }
}
//| with catch_panic() {                                   // its clause records `caught`
//|     let g = Guard::new();
//|     let tx = db.begin();
//|     parse(x) on_abort { event("cleanup"); log_entry(table[k]); event("after"); tx.rollback() }?;   // parse throws; table[k] then panics
//|     tx.commit();
//| }
//| //~ OUTCOME halt "oob"
//| //~ TRACE begin, cleanup, fatal:oob
