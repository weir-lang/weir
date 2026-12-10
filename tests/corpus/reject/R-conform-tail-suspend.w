// corpus.md §5.H.6 R-conform-tail-suspend ❌ R-Conform

// --- shared setup ---
effect Config { tail op get(key: Str) -> Str; }
fn read_file[t: Throw](key: Str) -> Str { t.throw("missing") }
// --- case ---
//~ ERROR R-Conform @8
handler NetConfig[io: Io] for Config shared { tail get(key: Str) { io.readable(); key } }
fn main() -> Str { with io = LocalExecutor { with c = NetConfig[io] { c.get("x") } } }
//| handler NetConfig for Config { fn get(&self, key: &str) -> String { sock.readable(); … } }  // once suspend escapes a tail clause
