// corpus.md §5.J A-panic-terminal-linear ✅ R-Terminal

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
// Under the root, `panic` has no edge. With `i` out of bounds, the program halts with `tx` unconsumed. The linear monitor stays silent. The trace shows that neither the abort consumer nor the destructor ran. Root `panic` is terminal: no edge, no guard needed. Halting runs neither witness.
//~ OUTCOME halt "oob"
//~ TRACE begin, fatal:oob
fn main[p: Panic]() -> Unit {
    with db = DbLog {
        let g = Guard {};
        let tx = begin[db]();
        let x = index[p](7) on_abort { event("consumer"); rollback[db](tx) };
        commit[db](tx);
        destroy g
    }
}
//| let g = Guard::new();
//| let tx = db.begin();
//| let x = v[i] on_abort { event("consumer"); tx.rollback() };
//| tx.commit(); drop(g);
//| //~ OUTCOME halt "oob"
//| //~ TRACE begin, fatal:oob
