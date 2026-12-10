// corpus.md §5.J A-rt-failsafe ✅ R-BoundSupply (`RtFailsafe`'s clause row is `{halt, Process, Signal}`)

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
// This is the entry-wrapper pattern. Entry-wrapper pattern: RtFailsafe's clause row {Signal, Process} fits `realtime`.
//~ OUTCOME halt "abort"
//~ TRACE signal:fault
fn cb[p: Panic](x: Int) -> Int within realtime { if x > 7 { p.panic("oob") } else { x } }
fn main[a: Signal, pr: Process]() -> Int {
    with fp = RtFailsafe[a, pr] { cb[fp](3) +% cb[fp](9) }
}
//| fn entry(out: &mut [f32], fault: &AtomicBool) with root { with rt_failsafe(fault) { cb(out) } }
