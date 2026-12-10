// corpus.md §5.H.6 R-with-propagates ❌ R-Edge(A), because R-With keeps `ω_esc`

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
fn read_file[t: Throw](key: Str) -> Str { t.throw("missing") }
// --- case ---
// The clause's outer `throw` escapes past the `with` while `tx` is live.
//~ ERROR R-Edge @22
//~ UNCHECKED violation linear
effect Config { fallible op get(key: Str) -> Str; }
handler FileConfig[t: Throw] for Config { fallible get(key: Str) { read_file[t](key) } }
fn main[t: Throw]() -> Unit {
    with db = DbLog {
        let tx = begin[db]();
        let v = with c = FileConfig[t] { c.get("x") };
        commit[db](tx)
    }
}
//| effect Config { fallible fn get(key: &str) -> String; }
//| let tx = db.begin();
//| with c = file_config() { c.get("x") };                     // clause: read_file(key)? (outer IoError)
//| tx.commit();
