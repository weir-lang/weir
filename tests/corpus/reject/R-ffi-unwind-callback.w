// corpus.md §5.J R-ffi-unwind-callback ❌ R-FFI-Unwind
// Under `catch_panic`, the callback takes an A edge.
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
//~ ERROR R-FFI-Unwind @22
//~ UNCHECKED violation foreign-unwind
extern "C" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn main() -> Unit {
    with cp = CatchPanic {
        let cmp = |a: Int, b: Int| -> Int { if a > 100 { cp.panic("cmp") } else { a -% b } };
        let r = sort_by(200, cmp);
        ()
    }
}
//| extern "C" fn sort_by(base: *mut u8, n: usize, cmp: extern "C" fn(*const u8, *const u8) -> i32);
//| with catch_panic() { unsafe { sort_by(p, n, |a, b| cmp_checked(a, b)) } }   // cmp_checked may panic
