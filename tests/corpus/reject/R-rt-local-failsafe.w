// corpus.md §5.J R-rt-local-failsafe ❌ R-BoundSupply, R-UnusedCap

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
// A direct root-to-callback call where the callee installs `rt_failsafe` internally. `cb`'s declared row still contains `panic`, and the root supplies it, so local installation does not discharge the incoming requirement.
//~ ERROR R-BoundSupply @22
//~ ERROR R-UnusedCap @19
fn cb[p: Panic, a: Signal, pr: Process](x: Int) -> Int within realtime {
    with fp = RtFailsafe[a, pr] { if x > 7 { fp.panic("oob") } else { x } }
}
fn main[p: Panic, a: Signal, pr: Process]() -> Int { cb[p, a, pr](3) }
//| fn cb(out: &mut [f32], fault: &AtomicBool) within realtime { with rt_failsafe(fault) { out[7] = 0.0; } }
//| fn entry(out: &mut [f32], fault: &AtomicBool) with root { cb(out, fault) }
